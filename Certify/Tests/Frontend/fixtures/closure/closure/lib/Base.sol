// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;
contract Base {
    uint256 internal total;
    function _add(uint256 v) internal { total += v; }
}
