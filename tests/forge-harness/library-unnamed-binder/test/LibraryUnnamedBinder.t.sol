// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

import {UnnamedBinder} from "../src/LibraryUnnamedBinder.sol";

contract LibraryUnnamedBinderForgeTest {
    function testUnnamedParameter() public {
        UnnamedBinder c = new UnnamedBinder();
        c.runParam();
        require(c.out() == 1, "the library's _arg0, not the contract's");
    }

    function testUnnamedReturn() public {
        UnnamedBinder c = new UnnamedBinder();
        c.runReturn();
        require(c.out() == 3, "the library's _ret0, not the contract's");
    }
}
