// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

/// Modifier arguments that allocate or hash memory, evaluated in the modified
/// function's scope before the modifier body runs.
contract ModifierArgAlloc {
    uint256 public seen;
    bytes32 public h;

    modifier record(bytes memory b) {
        seen = b.length;
        _;
    }

    modifier hashed(bytes32 x) {
        h = x;
        _;
    }

    function f(uint256 x) external record(abi.encode(x, x)) {
        seen += x;
    }

    function g(uint256 x) external hashed(keccak256(abi.encode(x))) {}
}
