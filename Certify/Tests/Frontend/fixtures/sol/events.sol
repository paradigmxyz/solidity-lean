pragma solidity ^0.8.35;

contract E {
    event Paid(address indexed to, uint256 amount);
    event Pinged();
    event Sent(address indexed, uint256);
    error Denied(uint256 code);
    error Closed();

    address payable owner;

    function pay(uint256 amount) public {
        emit Paid(owner, amount);
        emit Pinged();
        emit Sent(owner, amount);
    }
}
