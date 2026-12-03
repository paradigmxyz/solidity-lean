// SPDX-License-Identifier: MIT
pragma solidity ^0.8.35;

import {EvalOrderBytesNGetterHarnessTarget} from "../src/EvalOrderBytesNGetter.sol";

contract EvalOrderBytesNGetterForgeTest {
    function testGetters() public {
        EvalOrderBytesNGetterHarnessTarget t = new EvalOrderBytesNGetterHarnessTarget();
        require(t.data() == hex"1122334455667788", "data");
        require(t.b4() == 0xdeadbeef, "b4");
        require(t.small() == 7, "small");
        require(t.b1() == 0x5a, "b1");
        require(t.b16() == hex"000102030405060708090a0b0c0d0e0f", "b16");
        require(t.map(1) == hex"b0b1b2b3", "map");
    }

    function testSimple() public {
        EvalOrderBytesNGetterHarnessTarget t = new EvalOrderBytesNGetterHarnessTarget();
        require(t.simple() == 0x11, "simple");
        EvalOrderBytesNGetterHarnessTarget u = new EvalOrderBytesNGetterHarnessTarget();
        require(u.simpleTwice() == 0x22, "simpleTwice");
    }

    function testMapIdx() public {
        EvalOrderBytesNGetterHarnessTarget t = new EvalOrderBytesNGetterHarnessTarget();
        require(t.mapIdx() == 0xa1, "mapIdx");
        EvalOrderBytesNGetterHarnessTarget u = new EvalOrderBytesNGetterHarnessTarget();
        require(u.mapIdxTwice() == 0xc3, "mapIdxTwice");
    }

    function testStateIdx() public {
        EvalOrderBytesNGetterHarnessTarget t = new EvalOrderBytesNGetterHarnessTarget();
        require(t.stateIdx() == 0x22, "stateIdx");
        EvalOrderBytesNGetterHarnessTarget u = new EvalOrderBytesNGetterHarnessTarget();
        require(u.packedIdx() == 0xad, "packedIdx");
    }

    function testNestedIdx() public {
        EvalOrderBytesNGetterHarnessTarget t = new EvalOrderBytesNGetterHarnessTarget();
        require(t.nestedIdx() == 42, "nestedIdx");
    }
}
