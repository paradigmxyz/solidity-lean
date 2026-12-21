contract Holdings {
    mapping(address => mapping(uint256 => uint256)) public value;
    function credit(address owner, uint256 item, uint256 n) external { value[owner][item] = n; }
}
