contract Scale {
    function double(uint256 x) external pure returns (uint256) {
        unchecked { return x + x; }
    }
}
