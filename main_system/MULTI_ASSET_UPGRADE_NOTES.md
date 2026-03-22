# Multi-Asset Upgrade Notes

This project is being upgraded additively. The goal is to keep `btc_observer_v1_6.py` as the stable main skeleton while attaching four-pool flow, lifecycle/graduation, profile, factor-health, and research export layers around it.

## Existing Modules (reuse, do not rebuild)

- Observer main flow: `run_nightly_observer`
- Multi-symbol config and policy skeleton: `DEFAULT_SYMBOL_SPECS`, `STRATEGY_CONFIG["symbols"]`, `symbol_policy_overrides`
- State store: `observer_state.json`, `symbol_states`
- Signal/gate/trade plan preview: `signal_detail`, `trade_gate`, `build_trade_plan_preview`
- Market-state and strategy profile: `market_state`, `strategy_profile_for_state`
- Risk guard and pause rules: `evaluate_pause_rules`, `risk_guard_status`
- Position management: TP1/TP2, breakeven, SAR trailing, max hold
- Observer + historical backtest dual mode
- Dashboard / weekly report / backtest summary / diagnostics output chain
- Realtime observation prototype: `collect_binance_realtime_observation`
- News context prototype: `fetch_recent_news_items`, `summarize_news_context_for_symbols`

## Enhancement-Only Modules (extend, do not rewrite)

- Dashboard / weekly report / backtest summary: add multi-symbol and four-pool summaries
- Symbol policy: keep the old policy booleans, add graduation-aware guardrail context
- Risk guard: keep the old hard guard, add coin/direction/regime layered risk review
- Trade plan preview: keep the old format, enrich it with scheduler and pool fields
- Diagnostics: add coin / direction / regime / factor-health visibility
- Realtime observation: use it as scan and scheduler input, not as a hard dominant driver
- State: mount pool / lifecycle / profile / factor-health / graduation fields under the current state store

## New Add-On Modules

- Market scan pool manager
- Candidate pool manager
- Tradable pool manager
- Active position pool manager
- Four-pool transition rules
- Lifecycle state machine
- Graduation mechanism
- Strategy profile layer
- Layered factor health layer
- Dynamic multi-symbol semi-auto scheduler
- Main system / research system split
- Research-result guardrails
- `research_system/` standalone folder

## Four-Pool Flow Summary

1. `market_scan_pool`
   Purpose: everything currently scanned from the enabled universe.
   Minimum checks: data completeness, liquidity, volume, volatility, realtime activity hint.

2. `candidate_pool`
   Purpose: symbols that passed scan compression.
   Blockers: blacklist, thin liquidity/volume, incomplete data, invalid volatility.

3. `tradable_pool`
   Purpose: candidates that also pass profile, graduation, factor-health, risk, policy, and market-state compatibility.
   Note: tradable does not mean forced execution.

4. `active_position_pool`
   Purpose: the currently selected semi-auto validation slot, or an existing legacy open-position shadow.
   Guardrail: this remains additive and does not rewrite the current order/position flow.

## Lifecycle / Graduation Summary

- Lifecycle stages:
  `discovered -> observing -> paper -> semi_auto -> live_ready`
  Side exits: `disabled`, `retired`

- Graduation layers:
  coin-level, direction-level (`LONG` / `SHORT`), regime-level (`trend` / `mixed` / `range`)

- Conservative current posture:
  BTC keeps the broadest permissions.
  ETH short stays locked until short-side graduation is earned.
  SOL observer-only stays as a pre-graduation conservative posture, not a permanent role.

- Degrade / rollback triggers:
  negative paper edge, factor-health pause/retire, risk-guard pause, weak regime fit, repeated early failures.

## Conflict Points (explicitly not forced)

- Legacy per-symbol open-position handling is still preserved.
- `active_position_pool` is therefore an additive advisory layer and may carry a legacy open-position shadow when the current flow already opened a trade.
- No auto-order placement is added.
- RD-Agent must not write directly into the main system execution chain.

## Research System Structure

Suggested and now created:

```text
research_system/
  README.md
  consume_snapshot.py
  input_snapshots/
  reports/
  proposals/
  patch_suggestions/
```

Rules:

- Main system exports snapshots into `research_system/input_snapshots/`
- Research system consumes snapshots and produces:
  - report
  - proposal
  - patch suggestion
- Main system changes still require manual review
- RD-Agent should only work inside `research_system/`

## Minimal Example Outputs

### Four-Pool Summary

```text
Four-Pool Summary
  market_scan_pool_count: 3
  candidate_pool_count: 3
  tradable_pool_count: 2
  active_position_pool_count: 1
  active_position_symbols: BTC/USDT:USDT
```

### Dynamic Multi-Symbol Trade Plan

```text
Dynamic Multi-Symbol Trade Plan
  decision: execute_candidate
  selected_symbol: BTC/USDT:USDT
  selected_direction: LONG
  allow_active_position_pool: YES
  rank#1 BTC/USDT:USDT: tradable=YES, lifecycle=semi_auto, not_selected_reason=selected
  rank#2 ETH/USDT:USDT: tradable=YES, lifecycle=paper, not_selected_reason=ranked_behind_BTC/USDT:USDT
```

### Graduation Summary

```text
Lifecycle & Graduation Summary
  BTC/USDT:USDT: coin_stage=live_ready, LONG=live_ready, SHORT=semi_auto, trend=live_ready, mixed=paper
  ETH/USDT:USDT: coin_stage=semi_auto, LONG=semi_auto, SHORT=observing, trend=semi_auto, mixed=paper
  SOL/USDT:USDT: coin_stage=observing, LONG=observing, SHORT=observing, trend=observing, mixed=observing
```

### Strategy Profile Summary

```text
Strategy Profile Layer
  BTC/USDT:USDT: status=profiled, samples=23, preferred_directions=LONG,SHORT, preferred_regimes=trend
  ETH/USDT:USDT: status=profiled, samples=17, preferred_directions=LONG, preferred_regimes=trend
```

### Layered Factor Health Summary

```text
Layered Factor Health
  global_status: weak
  BTC/USDT:USDT: coin=healthy, LONG=healthy, SHORT=weak, trend=healthy, mixed=weak
  ETH/USDT:USDT: coin=healthy, LONG=healthy, SHORT=weak, trend=healthy, mixed=weak
```
