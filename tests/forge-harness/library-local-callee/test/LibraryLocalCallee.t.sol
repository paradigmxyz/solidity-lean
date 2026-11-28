// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

import {LibraryLocalCallee} from "../src/LibraryLocalCallee.sol";

contract LibraryLocalCalleeForgeTest {
    function testModifierLocalCallee() public {
        LibraryLocalCallee c = new LibraryLocalCallee();
        c.viaModifier();
        require(c.out() == 2, "the local pointer, not the library's update");
    }

    function testBodyLocalCallee() public {
        LibraryLocalCallee c = new LibraryLocalCallee();
        c.viaBody();
        require(c.out() == 2, "the local pointer, not the library's update");
    }
}
