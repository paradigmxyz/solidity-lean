contract Credit {
    uint256 public amount;
    function record(uint256 value) external { amount = value; }
}
