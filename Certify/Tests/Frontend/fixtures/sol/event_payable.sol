pragma solidity ^0.8.35;

contract E {
    event Paid(address indexed to, uint256 amount);

    address payable owner;

    function pay(uint256 amount) public {
        emit Paid(owner, amount);
    }
}
