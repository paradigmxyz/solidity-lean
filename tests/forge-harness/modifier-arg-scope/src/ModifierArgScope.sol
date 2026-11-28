// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.35;

/// Modifier arguments are evaluated in the modified function's scope. A caller
/// parameter may carry any name, including the names the model gives its own
/// hoist temporaries and argument bindings; each argument still reads the
/// caller's value.
contract PrefixScopeProbe {
    uint256 public seen;

    modifier record(uint256 a, uint256 b) {
        seen = a * 10 + b;
        _;
    }

    function seven() internal pure returns (uint256) {
        return 7;
    }

    function run(uint256 _sol_hoist_0) external record(seven(), _sol_hoist_0) {}
}

contract PrefixTwoHoists {
    uint256 public seen;

    modifier record3(uint256 a, uint256 b, uint256 c) {
        seen = a * 100 + b * 10 + c;
        _;
    }

    function seven() internal pure returns (uint256) {
        return 7;
    }

    function three() internal pure returns (uint256) {
        return 3;
    }

    function run(uint256 _sol_hoist_0, uint256 _sol_hoist_1)
        external
        record3(seven(), _sol_hoist_0, three() + _sol_hoist_1)
    {
        seen = seen * 10 + _sol_hoist_0;
    }
}

contract ModArgNameClash {
    uint256 public seen;

    modifier record(uint256 a, uint256 b) {
        seen = a * 10 + b;
        _;
    }

    function run(uint256 _sol_mod_arg0) external record(1, _sol_mod_arg0) {}
}
