// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

import {LibraryModifierScope} from "../src/LibraryModifierScope.sol";

contract LibraryModifierScopeForgeTest {
    function testLibraryModifierWritesThroughLibraryHelper() public {
        LibraryModifierScope c = new LibraryModifierScope();
        c.stepped(5);
        require(c.out() == 6006, "touch bumped a[0] before the body read it");
    }

    function testLibraryModifierCallsLibraryCheck() public {
        LibraryModifierScope c = new LibraryModifierScope();
        c.guarded(3);
        require(c.out() == 4, "guard ran the library's check");
        (bool ok, bytes memory data) =
            address(c).call(abi.encodeCall(LibraryModifierScope.guarded, (7)));
        require(!ok, "guard(7) reverts");
        require(keccak256(data) == keccak256(abi.encodeWithSignature("Error(string)", "seven")), "seven");
    }
}
