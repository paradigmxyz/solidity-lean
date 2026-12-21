// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;
import {Base} from "./lib/Base.sol";
contract Top is Base {
    function add(uint256 v) external { _add(v); }
}
