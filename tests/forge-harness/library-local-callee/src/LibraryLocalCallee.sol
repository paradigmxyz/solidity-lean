// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

/// A callee name that a local binds is that local, also in library code: the
/// local function pointer update shadows the private library function update.
library LocalCalleeLib {
    function update(uint256[1] memory a) private pure {
        a[0] = 1;
    }

    function chosen(uint256[1] memory a) private pure {
        a[0] = 2;
    }

    modifier applyUpdate(uint256[1] memory a) {
        function(uint256[1] memory) internal pure update = chosen;
        update(a);
        _;
    }

    function applyTo(uint256[1] memory a) internal pure applyUpdate(a) {}

    function applyInBody(uint256[1] memory a) internal pure {
        function(uint256[1] memory) internal pure update = chosen;
        update(a);
    }
}

contract LibraryLocalCallee {
    uint256 public out;

    function viaModifier() external {
        uint256[1] memory a;
        LocalCalleeLib.applyTo(a);
        out = a[0];
    }

    function viaBody() external {
        uint256[1] memory a;
        LocalCalleeLib.applyInBody(a);
        out = a[0];
    }
}
