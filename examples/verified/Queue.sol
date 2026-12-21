contract Queue {
    uint256[] public items;
    function append(uint256 n) external { items.push(n); }
    function remove() external { items.pop(); }
}
