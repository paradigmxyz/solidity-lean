// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

import {UnnamedModifierBinder} from "../src/LibraryUnnamedModifier.sol";

contract LibraryUnnamedModifierForgeTest {
    function testUnnamedModifierParameter() public {
        UnnamedModifierBinder c = new UnnamedModifierBinder();
        c.runModifier();
        require(c.out() == 5, "the library's _mod0");
    }
}
