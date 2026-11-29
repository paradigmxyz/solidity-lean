// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

import {ModifierArgAlloc} from "../src/ModifierArgAlloc.sol";

contract ModifierArgAllocForgeTest {
    function testEncodedArgument() public {
        ModifierArgAlloc c = new ModifierArgAlloc();
        c.f(5);
        require(c.seen() == 69, "record saw 64 encoded bytes, then the body added 5");
    }

    function testHashedArgument() public {
        ModifierArgAlloc c = new ModifierArgAlloc();
        c.g(5);
        require(c.h() == keccak256(abi.encode(uint256(5))), "hashed saw keccak256(abi.encode(5))");
    }
}
