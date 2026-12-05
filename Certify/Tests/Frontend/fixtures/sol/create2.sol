pragma solidity ^0.8.35;

contract Deployer {
    function deploy(bytes memory code, uint256 salt) public returns (address target) {
        assembly {
            target := create2(0, add(code, 32), mload(code), salt)
        }
    }
}
