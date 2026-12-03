// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// The strategy a Yearn-style keeper drives: `harvest` realizes the strategy's profit since the
/// last report and returns it, `tend` puts idle funds to work and returns how much it invested.
interface IStrategy {
    function harvest() external returns (uint256 profit);
    function tend() external returns (uint256 invested);
}

/// A keeper's bookkeeping around the one strategy it is bound to at compile time: it records what
/// each call to the strategy returns. Every call is a zero-value CALL of a non-view interface
/// function with no argument words on the constant strategy address, with one word returned.
contract Harvester {
    IStrategy public constant STRATEGY = IStrategy(0x3a9C8b6F1E2D4f5a6B7C8D9E0F1A2B3c4D5e6f70);
    uint256 public lastProfit;
    uint256 public totalProfit;
    uint256 public totalInvested;

    /// Harvest the strategy and book the profit: one CALL.
    function harvestStrategy() external {
        uint256 p = STRATEGY.harvest();
        lastProfit = p;
        totalProfit += p;
    }

    /// Tend the strategy, book and return what it invested: one CALL.
    function tendStrategy() external returns (uint256 invested) {
        invested = STRATEGY.tend();
        totalInvested += invested;
    }

    /// Harvest, then tend: two CALLs on one path, both answers booked after the calls. The locals are
    /// declared first and assigned the answers (the form slice 1's erasure keeps fresh between calls).
    function harvestAndTend() external {
        uint256 p;
        uint256 i;
        p = STRATEGY.harvest();
        i = STRATEGY.tend();
        lastProfit = p;
        totalProfit += p;
        totalInvested += i;
    }
}
