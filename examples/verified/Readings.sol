contract Readings {
    struct Pair { uint16 first; uint16 last; }
    Pair public pair;
    function update(uint16 x) external { pair.first = pair.last; pair.last = x; }
}
