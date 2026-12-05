pragma solidity ^0.8.35;

contract C {
    function f(bytes memory data, uint256 x) public pure returns (uint256) {
        assert(x != 1);
        require(x != 2, "two");
        uint256 y = abi.decode(data, (uint256));
        return y + x;
    }
}
