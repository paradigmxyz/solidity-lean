// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

/// A library modifier's body is library code: its unqualified calls name the
/// library's own functions, wherever the modified library function is inlined.
library LmsSteps {
    function _bump(uint256[1] memory part) private pure {
        part[0] += 1;
    }

    function _check(uint256 v) private pure {
        require(v != 7, "seven");
    }

    modifier touch(uint256[1] memory part) {
        _bump(part);
        _;
    }

    modifier guard(uint256 v) {
        _check(v);
        _;
    }

    function step(uint256[1] memory a) internal pure touch(a) returns (uint256 r) {
        r = a[0];
    }

    function checked(uint256 v) internal pure guard(v) returns (uint256) {
        return v + 1;
    }
}

contract LibraryModifierScope {
    uint256 public out;

    /// The same name as the library's modifier, taking a word.
    modifier touch(uint256) {
        _;
    }

    function stepped(uint256 x) external {
        uint256[1] memory a;
        a[0] = x;
        uint256 r = LmsSteps.step(a);
        out = r * 1000 + a[0];
    }

    function guarded(uint256 v) external touch(v) {
        out = LmsSteps.checked(v);
    }
}
