// SPDX-License-Identifier: MIT
pragma solidity ^0.8.35;

// Public getters of bytesN state variables return the stored value (left-aligned), and an
// index expression whose index calls an internal function reads a bytesN base before that call,
// as solc evaluates it: `map[next()][next()]` reads `map[t0]` between the two calls, and
// `data[bump()]` reads `data` before `bump()` overwrites it. A nested mapping base is a slot,
// not a value, and keeps its order.
contract EvalOrderBytesNGetterHarnessTarget {
    bytes32 public data = hex"1122334455667788";
    bytes4 public b4 = 0xdeadbeef;
    uint8 public small = 7;
    bytes1 public b1 = 0x5a;
    bytes16 public b16 = hex"000102030405060708090a0b0c0d0e0f";
    uint256 public idx;
    mapping(uint256 => bytes32) public map;
    mapping(uint256 => mapping(uint256 => uint256)) public nested;
    uint256 public calls;

    constructor() {
        map[0] = hex"a0a1a2a3";
        map[1] = hex"b0b1b2b3";
        map[2] = hex"c0c1c2c3";
        map[3] = hex"d0d1d2d3";
        nested[0][1] = 42;
        nested[2][3] = 99;
    }

    function next() internal returns (uint256) {
        return calls++;
    }

    function bump() internal returns (uint256) {
        data = bytes32(0);
        b4 = 0;
        return 1;
    }

    function simple() external returns (bytes1) {
        return data[idx++];
    }

    function simpleTwice() external returns (bytes1) {
        data[idx++];
        return data[idx++];
    }

    function mapIdx() external returns (bytes1) {
        return map[next()][next()];
    }

    function mapIdxTwice() external returns (bytes1) {
        map[next()][next()];
        return map[next()][next()];
    }

    function stateIdx() external returns (bytes1) {
        return data[bump()];
    }

    function packedIdx() external returns (bytes1) {
        return b4[bump()];
    }

    function nestedIdx() external returns (uint256) {
        return nested[next()][next()];
    }
}
