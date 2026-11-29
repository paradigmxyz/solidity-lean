// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

/// Nested types are scoped per contract: outside INested's hierarchy the bare
/// names W, S and U are the file-level contract, struct and value type, and
/// inside it they are INested's own.
interface INested {
    enum W { X, Y, Z }
    struct S { uint256 a; }
    type U is uint8;
}

contract W {}

struct S {
    uint256 a;
    uint256 b;
}

type U is uint128;

contract NestedTypeScope {
    uint256 public out;

    function asContract(W w) external {
        out = uint256(uint160(address(w)));
    }

    function asStruct(uint256 a, uint256 b) external {
        S memory s = S(a, b);
        out = s.a + s.b;
    }

    function asUdvt(uint128 x) external {
        out = uint256(U.unwrap(U.wrap(x)));
    }

    function asEnum(INested.W e) external {
        out = uint256(e);
    }
}

contract NestedTypeScopeDerived is INested {
    uint256 public out;

    function asNested(W e) external {
        S memory s = S(uint256(e));
        out = s.a + uint256(U.unwrap(U.wrap(7))) * 100;
    }
}
