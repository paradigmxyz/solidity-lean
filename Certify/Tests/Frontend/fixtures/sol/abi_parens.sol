pragma solidity ^0.8.35;

library L {
    function decode(uint256 self, uint256 a, uint256 b) internal pure returns (uint256) {
        return self + a + b;
    }
}

contract C {
    using L for uint256;

    function f(uint256 abi, uint256 x) public pure returns (uint256) {
        return abi.decode(1, (x));
    }
}
