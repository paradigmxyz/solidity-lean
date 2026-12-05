pragma solidity ^0.8.35;

contract Owned {
    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);

    address owner;
    mapping(address => uint256) balances;
    mapping(uint256 => address) nominees;

    constructor() {
        owner = msg.sender;
    }

    function transferOwnership(address newOwner) public {
        require(msg.sender == owner);
        require(newOwner != address(0));
        address previous = owner;
        address[] memory trail = new address[](2);
        trail[0] = previous;
        trail[1] = newOwner;
        nominees[balances[previous]] = trail[0];
        owner = newOwner;
        emit OwnershipTransferred(previous, newOwner);
    }
}
