// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

import {PrefixScopeProbe, PrefixTwoHoists, ModArgNameClash} from "../src/ModifierArgScope.sol";

contract ModifierArgScopeForgeTest {
    function testHoistNamedParameter() public {
        PrefixScopeProbe p = new PrefixScopeProbe();
        p.run(5);
        require(p.seen() == 75, "the second argument reads the parameter");
    }

    function testTwoHoists() public {
        PrefixTwoHoists p = new PrefixTwoHoists();
        p.run(5, 4);
        require(p.seen() == 7575, "record3(7, 5, 7), then the body appends 5");
    }

    function testModArgNamedParameter() public {
        ModArgNameClash p = new ModArgNameClash();
        p.run(5);
        require(p.seen() == 15, "the second argument reads the parameter");
    }
}
