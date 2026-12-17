contract Stock {
    mapping(address => uint256) public total;
    function set(address who, uint256 value) external { total[who] = value; }
}
