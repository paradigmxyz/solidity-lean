// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

contract YulFragment {
    uint256 public total;

    function run(uint256 a) public returns (uint256 r) {
        uint256 x = a;
        assembly {
            let t := add(x, 1)
            switch t
            case 0 { r := 7 }
            default { r := mul(t, 2) }
            for { let i := 0 } lt(i, 3) { i := add(i, 1) } {
                if eq(i, 2) { break }
            }
            sstore(total.slot, r)
        }
    }
}
