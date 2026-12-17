contract Totals {
    uint24 public last;
    uint24 public next;
    function set(uint24 value) external { next = value; }
}
