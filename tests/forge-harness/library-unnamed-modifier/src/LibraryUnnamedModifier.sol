// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

/// The same for an unnamed parameter of a library modifier (_mod0). The caller
/// declares no _mod0 here: the model's type checker refuses a library private
/// function that shares a name with a function of the calling contract.
library UnnamedModLib {
    function _mod0(uint256[1] memory a) private pure {
        a[0] = 5;
    }

    modifier touch(uint256, uint256[1] memory a) {
        _mod0(a);
        _;
    }

    function viaModifier(uint256[1] memory a) internal pure touch(0, a) {}
}

contract UnnamedModifierBinder {
    uint256 public out;

    function runModifier() external {
        uint256[1] memory a;
        UnnamedModLib.viaModifier(a);
        out = a[0];
    }
}
