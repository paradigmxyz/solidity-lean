pragma solidity ^0.8.35;

contract C {
    function assert(bool) internal pure {}

    function f() public pure returns (uint256) {
        assert(false);
        return 7;
    }
}
