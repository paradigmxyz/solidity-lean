// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

/// An unnamed parameter or return declares no identifier: a call to a library
/// function named like the model's placeholder for it (_arg0, _ret0) still
/// names the library function, never the calling contract's same-named one.
library UnnamedLib {
    function _arg0(uint256[1] memory a) private pure {
        a[0] = 1;
    }

    function _ret0(uint256[1] memory a) private pure {
        a[0] = 3;
    }

    function viaParam(uint256, uint256[1] memory a) internal pure {
        _arg0(a);
    }

    function viaReturn(uint256[1] memory a) internal pure returns (uint256) {
        _ret0(a);
        return a[0];
    }
}

contract UnnamedBinder {
    uint256 public out;

    function _arg0(uint256[1] memory a) internal pure {
        a[0] = 2;
    }

    function _ret0(uint256[1] memory a) internal pure {
        a[0] = 4;
    }

    function runParam() external {
        uint256[1] memory a;
        UnnamedLib.viaParam(0, a);
        out = a[0];
    }

    function runReturn() external {
        uint256[1] memory a;
        out = UnnamedLib.viaReturn(a);
    }
}
