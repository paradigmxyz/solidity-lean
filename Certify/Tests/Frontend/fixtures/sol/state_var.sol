pragma solidity ^0.8.35;

contract C {
    uint256 x;

    function f() public view returns (uint256) {
        return x;
    }
}
