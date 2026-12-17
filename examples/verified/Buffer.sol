contract Buffer {
    uint64[4] public samples;
    function set(uint256 i, uint64 v) external { samples[i] = v; }
}
