// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

import {W, NestedTypeScope, NestedTypeScopeDerived} from "../src/NestedTypeScope.sol";

contract NestedTypeScopeForgeTest {
    function testBareNamesAreFileLevel() public {
        NestedTypeScope c = new NestedTypeScope();
        c.asContract(W(address(0x1234)));
        require(c.out() == 0x1234, "W is the contract: any address passes");
        c.asStruct(3, 4);
        require(c.out() == 7, "S is the two-field struct");
        c.asUdvt(300);
        require(c.out() == 300, "U wraps uint128");
    }

    function testQualifiedEnum() public {
        NestedTypeScope c = new NestedTypeScope();
        (bool ok, ) = address(c).call(abi.encodeWithSignature("asEnum(uint8)", 2));
        require(ok && c.out() == 2, "INested.W.Z is 2");
    }

    function testBareNamesInsideTheHierarchy() public {
        NestedTypeScopeDerived d = new NestedTypeScopeDerived();
        (bool ok, ) = address(d).call(abi.encodeWithSignature("asNested(uint8)", 2));
        require(ok && d.out() == 702, "W, S and U are INested's");
        (bool bad, ) = address(d).call(abi.encodeWithSignature("asNested(uint8)", 3));
        require(!bad, "3 is outside INested.W");
    }
}
