"""Keccak-256, RLP and secp256k1 signing of legacy transactions, in plain Python.

The generator signs every call itself, with the standard library only, so that neither the model
nor the reference builds the inputs the two are compared on. Both runners decode the signed bytes
and recover the sender from the signature: a wrong hash or signature makes the sender an account
with no balance, which both reject, and compare.py fails every row with a rejected call.

The nonce of a signature is HMAC-SHA256 of the key and the message hash: deterministic, so the
cases are the same bytes on every run (not RFC 6979, which only a signer that must resist side
channels needs).
"""

import hashlib
import hmac

_RC = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000,
    0x000000000000808B, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
]
# Rotation offsets r[x][y] of the rho step.
_ROT = [[0, 36, 3, 41, 18], [1, 44, 10, 45, 2], [62, 6, 43, 15, 61], [28, 55, 25, 21, 56],
        [27, 20, 39, 8, 14]]
_MASK = (1 << 64) - 1
_RATE = 136


def _rol(v: int, n: int) -> int:
    return ((v << n) | (v >> (64 - n))) & _MASK if n else v


def _keccak_f(a: list[list[int]]) -> list[list[int]]:
    for rc in _RC:
        c = [a[x][0] ^ a[x][1] ^ a[x][2] ^ a[x][3] ^ a[x][4] for x in range(5)]
        d = [c[(x - 1) % 5] ^ _rol(c[(x + 1) % 5], 1) for x in range(5)]
        a = [[a[x][y] ^ d[x] for y in range(5)] for x in range(5)]
        b = [[0] * 5 for _ in range(5)]
        for x in range(5):
            for y in range(5):
                b[y][(2 * x + 3 * y) % 5] = _rol(a[x][y], _ROT[x][y])
        a = [[b[x][y] ^ (~b[(x + 1) % 5][y] & _MASK & b[(x + 2) % 5][y]) for y in range(5)]
             for x in range(5)]
        a[0][0] ^= rc
    return a


def keccak256(data: bytes) -> bytes:
    """Keccak-256 as Ethereum uses it (the original padding, not SHA3-256's)."""
    padded = bytearray(data)
    padded.append(0x01)
    while len(padded) % _RATE:
        padded.append(0)
    padded[-1] |= 0x80
    a = [[0] * 5 for _ in range(5)]
    for block in range(0, len(padded), _RATE):
        for i in range(_RATE // 8):
            a[i % 5][i // 5] ^= int.from_bytes(padded[block + 8 * i:block + 8 * i + 8], "little")
        a = _keccak_f(a)
    return b"".join(a[i % 5][i // 5].to_bytes(8, "little") for i in range(4))


def int_bytes(n: int) -> bytes:
    """The big-endian bytes of n without leading zeros (b"" for 0), as RLP encodes a scalar."""
    if n < 0:
        raise ValueError("negative scalar")
    return n.to_bytes((n.bit_length() + 7) // 8, "big")


def rlp(item) -> bytes:
    """RLP of bytes, a non-negative int, or a list of those."""
    if isinstance(item, int) and not isinstance(item, bool):
        item = int_bytes(item)
    if isinstance(item, (bytes, bytearray)):
        if len(item) == 1 and item[0] < 0x80:
            return bytes(item)
        return _length(len(item), 0x80) + bytes(item)
    if isinstance(item, list):
        payload = b"".join(rlp(i) for i in item)
        return _length(len(payload), 0xC0) + payload
    raise TypeError(f"cannot RLP-encode {type(item).__name__}")


def _length(n: int, offset: int) -> bytes:
    if n < 56:
        return bytes([offset + n])
    size = int_bytes(n)
    return bytes([offset + 55 + len(size)]) + size


# secp256k1.
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)


def point_add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    if p[0] == q[0] and (p[1] + q[1]) % P == 0:
        return None
    if p == q:
        m = 3 * p[0] * p[0] * pow(2 * p[1], -1, P) % P
    else:
        m = (q[1] - p[1]) * pow(q[0] - p[0], -1, P) % P
    x = (m * m - p[0] - q[0]) % P
    return x, (m * (p[0] - x) - p[1]) % P


def point_mul(k: int, p=G):
    result = None
    while k:
        if k & 1:
            result = point_add(result, p)
        p = point_add(p, p)
        k >>= 1
    return result


def address_of(private_key: int) -> bytes:
    x, y = point_mul(private_key)
    return keccak256(x.to_bytes(32, "big") + y.to_bytes(32, "big"))[12:]


def sign(private_key: int, digest: bytes) -> tuple[int, int, int]:
    """(r, s, recovery id) of digest, with s in the lower half of the order (EIP-2)."""
    z = int.from_bytes(digest, "big")
    counter = 0
    while True:
        mac = hmac.new(private_key.to_bytes(32, "big"), digest + bytes([counter]), hashlib.sha256)
        k = int.from_bytes(mac.digest(), "big") % N
        counter += 1
        if k == 0:
            continue
        rx, ry = point_mul(k)
        r = rx % N
        s = pow(k, -1, N) * (z + r * private_key) % N
        if r == 0 or s == 0:
            continue
        recovery = (ry & 1) | (2 if rx >= N else 0)
        if s > N // 2:
            s, recovery = N - s, recovery ^ 1
        return r, s, recovery


def verify(public, digest: bytes, r: int, s: int) -> bool:
    """Whether (r, s) signs digest for the public point."""
    z = int.from_bytes(digest, "big")
    w = pow(s, -1, N)
    q = point_add(point_mul(z * w % N), point_mul(r * w % N, public))
    return q is not None and q[0] % N == r


def signing_hash(chain_id: int, nonce: int, gas_price: int, gas: int, to: bytes, value: int,
                 data: bytes) -> bytes:
    """The hash an EIP-155 legacy transaction signs."""
    return keccak256(rlp([nonce, gas_price, gas, to, value, data, chain_id, 0, 0]))


def legacy_tx(private_key: int, chain_id: int, nonce: int, gas_price: int, gas: int, to: bytes,
              value: int, data: bytes) -> bytes:
    """A signed EIP-155 legacy transaction."""
    r, s, recovery = sign(private_key,
                          signing_hash(chain_id, nonce, gas_price, gas, to, value, data))
    return rlp([nonce, gas_price, gas, to, value, data, recovery + 35 + 2 * chain_id, r, s])


def intrinsic_gas(fork: str, data: bytes) -> int:
    """The least gas limit of a call with data at fork: the intrinsic gas of a call, and at Osaka
    the call data floor of EIP-7623 when it is higher."""
    zeros = data.count(0)
    nonzero = len(data) - zeros
    regular = 21000 + 4 * zeros + 16 * nonzero
    if fork == "Cancun":
        return regular
    if fork == "Osaka":
        return max(regular, 21000 + 10 * (zeros + 4 * nonzero))
    raise ValueError(f"no intrinsic gas rule for {fork}")
