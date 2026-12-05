// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// The strategy a Yearn-style vault lends to: `harvest` realizes the strategy's profit since the
/// last report and returns it, `withdraw` frees up to `amount` for the vault and returns the loss
/// it took doing so (Yearn v2's `IStrategy.withdraw(uint256) returns (uint256 loss)`).
interface IStrategy {
    function harvest() external returns (uint256 profit);
    function withdraw(uint256 amount) external returns (uint256 loss);
}

/// The vault's bookkeeping around its one strategy: it records what each call to the strategy
/// returns. Every call is a zero-value CALL of a non-view interface function on the strategy
/// address held in storage, with word arguments and one word returned.
contract StrategyVault {
    IStrategy public strategy;
    uint256 public totalLoss;
    uint256 public lastProfit;

    /// Point the vault at a new strategy.
    function setStrategy(IStrategy s) external {
        strategy = s;
    }

    /// Pull `amount` back from the strategy and book the loss it reports: one CALL.
    function withdrawFromStrategy(uint256 amount) external returns (uint256 loss) {
        loss = strategy.withdraw(amount);
        totalLoss += loss;
    }

    /// Harvest the strategy, record the profit, then withdraw it and book the loss: two CALLs on
    /// one path, the second reading the strategy from storage again after the first returned.
    function harvestAndWithdraw() external returns (uint256 profit) {
        profit = strategy.harvest();
        lastProfit = profit;
        totalLoss += strategy.withdraw(profit);
    }
}
