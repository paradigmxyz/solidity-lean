pragma solidity ^0.8.35;

contract C {
    function require(bool) internal pure {}

    function f() public pure returns (uint256) {
        require(false);
        return 7;
    }
}
