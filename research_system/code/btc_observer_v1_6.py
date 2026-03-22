"""
BTC Observer v1.6
Practical paper-test observer for once-per-night runs.

Goal:
- Simple, readable, practical daily observer for BTC
- Focus on market filtering, stop-trading protection, and clear logs
- No auto-execution, no Binance order placement

Run:
    python btc_observer_v1_6.py
    python btc_observer_v1_6.py --mode backtest
    python btc_observer_v1_6.py --mode observer
    python btc_observer_v1_6.py --mode both

Main outputs:
- Observer mode:
  - dashboard.txt
  - prediction_log.csv
  - backtest_trades.csv
  - equity_curve.csv
  - btc_chart.png
  - equity_curve.png
  - weekly_report.txt
  - observer_state.json
- Backtest mode:
  - historical_backtest_trades.csv
  - historical_equity_curve.csv
  - historical_btc_chart.png
  - historical_equity_curve.png
  - backtest_summary.txt

Notes:
- Designed to run once per night.
- Keeps ONE paper position at a time.
- Uses closed-candle logic only.
- Uses simple risk-based sizing for paper testing.

Additive multi-asset upgrade note:
- Existing modules reused, not rebuilt:
  observer main flow, multi-symbol config/policy, state store, signal/gate,
  trade-plan preview, market-state/strategy profile, risk guard, position
  management, observer/backtest dual mode, dashboard/weekly/backtest summary,
  realtime observation prototype, news context prototype.
- Enhancement-only modules:
  dashboard/report summaries, symbol policy interpretation, risk diagnostics,
  trade-plan preview, realtime observation usage, state attachments.
- New add-on modules:
  four-pool state skeleton, pool transition logging, lifecycle/graduation
  skeleton, strategy profile layer, layered factor health layer, dynamic
  semi-auto scheduling layer, research snapshot export, separate research_system
  folder interface.

Guardrails:
- run_nightly_observer remains the main observer loop.
- Existing open_position / maybe_close_position flow is preserved.
- Research outputs are proposal/report only; no direct auto-execution path.
"""

from __future__ import annotations

import argparse
import base64
import copy
import hashlib
import html
import json
import math
import os
import re
import shutil
import socket
import ssl
import struct
import time
import xml.etree.ElementTree as ET
from collections import Counter, deque
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from typing import Any, Dict, List, Optional, Tuple
from urllib.request import Request, urlopen

import ccxt
import matplotlib.pyplot as plt
import numpy as np
import pandas as pd

# ------------------------
# Config
# ------------------------

SYMBOL = "BTC/USDT:USDT"
TIMEFRAME = "1h"
LIMIT = 1500

START_BALANCE = 10000.0
RISK_PER_TRADE = 0.01          # 1% paper risk per trade
STOP_ATR_MULT = 1.8
TAKE_ATR_MULT = 2.8
MAX_HOLD_HOURS = 72

EMA_FAST = 20
EMA_SLOW = 50
EMA_MACRO = 200
RSI_LEN = 14
ATR_LEN = 14
ADX_LEN = 14

TREND_THRESHOLD = 70
MIXED_THRESHOLD = 85

RANGE_ADX_MAX = 15
TREND_ADX_MIN = 25
STRONG_ADX = 23

VOL_MIN_ATR_PCT = 0.003        # 0.30%
VOL_MAX_ATR_PCT = 0.035        # 3.50%
LONG_PULLBACK_SCORE_ENABLED = False
SHORT_PULLBACK_SCORE_ENABLED = False
ENABLE_LONG_TREND_CHASE_FILTER = True
LONG_TREND_CHASE_FILTER_EMA_ENABLED = True
LONG_TREND_CHASE_FILTER_BAR_EXPANSION_ENABLED = True
HISTORICAL_DEFAULT_LONG_PULLBACK_SCORE_ENABLED = False
HISTORICAL_DEFAULT_SHORT_PULLBACK_SCORE_ENABLED = False
HISTORICAL_DEFAULT_LONG_TREND_CHASE_FILTER_EMA_ENABLED = False
HISTORICAL_DEFAULT_LONG_TREND_CHASE_FILTER_BAR_EXPANSION_ENABLED = True
LONG_TREND_MAX_EMA20_EXTENSION_ATR = 1.0
LONG_TREND_MAX_EMA20_EXTENSION_PCT = 0.012
LONG_TREND_MAX_BAR_RANGE_ATR = 1.8
LONG_TREND_MAX_TWO_BAR_RANGE_ATR = 3.0

MAX_CONSECUTIVE_LOSSES = 3
LOSS_STREAK_PAUSE_HOURS = 24
MAX_DRAWDOWN_PCT = 0.12        # 12%
DRAWDOWN_PAUSE_HOURS = 48

FEE_RATE = 0.0004              # 0.04% each side, simplified
SLIPPAGE_RATE = 0.0003         # 0.03% each side, simplified

STATE_FILE = "observer_state.json"
PREDICTION_LOG = "prediction_log.csv"
TRADES_LOG = "backtest_trades.csv"
EQUITY_LOG = "equity_curve.csv"
BACKTEST_SUMMARY_FILE = "backtest_summary.txt"
HISTORICAL_TRADES_LOG = "historical_backtest_trades.csv"
HISTORICAL_EQUITY_LOG = "historical_equity_curve.csv"
DASHBOARD_FILE = "dashboard.txt"
WEEKLY_REPORT_FILE = "weekly_report.txt"
NEWS_DEBUG_LOG = "news_context.csv"
BTC_CHART_FILE = "btc_chart.png"
EQUITY_CHART_FILE = "equity_curve.png"
HISTORICAL_BTC_CHART_FILE = "historical_btc_chart.png"
HISTORICAL_EQUITY_CHART_FILE = "historical_equity_curve.png"
OBSERVER_MODE = "observer"
HISTORICAL_MODE = "historical"
OBSERVER_STATE_SOURCE = "observer_state_json"
HISTORICAL_STATE_SOURCE = "historical_backtest_fresh_state"
LEGACY_ARCHIVE_DIR = os.path.join("archive", "legacy_backup")
BINANCE_FUTURES_WS_HOST = "fstream.binance.com"
BINANCE_FUTURES_WS_PORT = 443
REALTIME_OBSERVER_BOOTSTRAP_LIMIT = 250
REALTIME_OBSERVER_WINDOW_1M_SECONDS = 60
REALTIME_OBSERVER_WINDOW_3M_SECONDS = 180
REALTIME_OBSERVER_STREAM_SECONDS = 6.0
REALTIME_OBSERVER_SOCKET_TIMEOUT = 1.0
REALTIME_BREAKOUT_WATCH_PCT_3M = 0.25
NEWS_LOOKBACK_HOURS = 24
NEWS_FETCH_LIMIT_PER_SOURCE = 12
DEBUG_NEWS_OUTPUT = False
NEWS_SOURCE_FEEDS = [
    {
        "source": "CoinDesk",
        "url": "https://www.coindesk.com/arc/outboundfeeds/rss/",
    },
    {
        "source": "Cointelegraph",
        "url": "https://cointelegraph.com/rss",
    },
]

# ------------------------
# Additive multi-asset upgrade skeleton
# ------------------------

MODULE_CLASSIFICATION = {
    "existing_modules": [
        "observer_main_flow",
        "multi_symbol_config_and_symbol_policy",
        "state_store_symbol_states",
        "signal_gate_trade_plan_preview",
        "market_state_strategy_profile",
        "risk_guard_pause_rules",
        "position_management",
        "observer_and_historical_backtest_modes",
        "dashboard_weekly_report_backtest_summary_diagnostics",
        "realtime_observation_prototype",
        "news_context_prototype",
    ],
    "enhancement_only_modules": [
        "dashboard_weekly_backtest_summary_multi_pool_view",
        "symbol_policy_graduation_overlay",
        "risk_guard_multi_layer_degrade_overlay",
        "trade_plan_preview_multi_symbol_scheduler_overlay",
        "diagnostics_coin_direction_regime_factor_health",
        "realtime_observation_scan_input_overlay",
        "state_pool_lifecycle_profile_factor_health_mount_points",
    ],
    "new_add_on_modules": [
        "market_scan_pool_manager",
        "candidate_pool_manager",
        "tradable_pool_manager",
        "active_position_pool_manager",
        "four_pool_transition_rules",
        "lifecycle_state_machine",
        "graduation_mechanism",
        "strategy_profile_layer",
        "layered_factor_health_layer",
        "dynamic_multi_symbol_semi_auto_scheduler",
        "main_vs_research_split",
        "research_result_guardrails",
        "research_system_folder",
    ],
    "conflict_points": [
        (
            "legacy_per_symbol_open_position_flow_vs_single_active_position_pool: "
            "kept as additive advisory layer for now; not forcibly rewritten."
        ),
    ],
}

MARKET_SCAN_POOL = "market_scan_pool"
CANDIDATE_POOL = "candidate_pool"
TRADABLE_POOL = "tradable_pool"
ACTIVE_POSITION_POOL = "active_position_pool"
POOL_NAMES = [
    MARKET_SCAN_POOL,
    CANDIDATE_POOL,
    TRADABLE_POOL,
    ACTIVE_POSITION_POOL,
]
POOL_TRANSITION_LOG_LIMIT = 80
SCAN_LOGIC_VERSION = "phase_1_to_7_additive_skeleton"
LIFECYCLE_STAGES = [
    "discovered",
    "observing",
    "paper",
    "semi_auto",
    "live_ready",
    "disabled",
    "retired",
]
LIFECYCLE_STAGE_RANK = {stage: idx for idx, stage in enumerate(LIFECYCLE_STAGES)}
FACTOR_HEALTH_STATES = ["healthy", "weak", "degraded", "paused", "retired"]
FACTOR_HEALTH_RANK = {label: idx for idx, label in enumerate(FACTOR_HEALTH_STATES)}
GRADUATION_STAGE_RANK = {
    "discovered": 0,
    "observing": 1,
    "paper": 2,
    "semi_auto": 3,
    "live_ready": 4,
    "disabled": -1,
    "retired": -2,
}
DEFAULT_COIN_CLASS_BY_SYMBOL = {
    "BTC/USDT:USDT": "core",
    "ETH/USDT:USDT": "core",
    "SOL/USDT:USDT": "experimental",
}
SUPPORTED_COIN_CLASSES = ["core", "candidate", "experimental", "blacklist"]
RESEARCH_SYSTEM_DIR = "research_system"
RESEARCH_INPUT_DIR = os.path.join(RESEARCH_SYSTEM_DIR, "input_snapshots")
RESEARCH_REPORT_DIR = os.path.join(RESEARCH_SYSTEM_DIR, "reports")
RESEARCH_PROPOSAL_DIR = os.path.join(RESEARCH_SYSTEM_DIR, "proposals")
RESEARCH_PATCH_DIR = os.path.join(RESEARCH_SYSTEM_DIR, "patch_suggestions")
RESEARCH_SNAPSHOT_FILE = os.path.join(RESEARCH_INPUT_DIR, "latest_research_snapshot.json")
RESEARCH_SNAPSHOT_HISTORY_LIMIT = 12

TRADE_LOG_COLUMNS = [
    "trade_id",
    "symbol",
    "timeframe",
    "strategy_type",
    "entry_time",
    "exit_time",
    "side",
    "entry_price",
    "exit_price",
    "stop_price",
    "take_price",
    "initial_stop_price",
    "current_stop_price",
    "take_profit_1",
    "take_profit_2",
    "risk_R",
    "qty",
    "remaining_qty_at_exit",
    "gross_pnl",
    "fees_slippage",
    "net_pnl",
    "hold_hours",
    "exit_reason",
    "entry_signal_score",
    "market_state_at_entry",
    "sar_at_entry",
    "atr_at_entry",
    "atr_pct_at_entry",
    "atr_regime_label",
    "bar_range_atr_at_entry",
    "two_bar_range_atr_at_entry",
    "atr_risk_budget_multiplier",
    "adx_at_entry",
    "rsi_at_entry",
    "ema20_at_entry",
    "ema50_at_entry",
    "ema200_at_entry",
    "signal_breakdown",
    "entry_reasons",
    "reject_reason",
    "reject_reasons",
    "breakout_quality_score",
    "continuation_quality_score",
    "entry_quality_label",
    "early_failure_bucket",
    "management_flags",
    "management_event_log",
    "current_stop_updates_count",
    "breakeven_triggered",
    "partial_tp_triggered",
    "trailing_triggered",
    "tp_stage_reached",
]

SIGNAL_BREAKDOWN_COMPONENTS = [
    "macro_trend_score",
    "ema_structure_score",
    "momentum_score",
    "sar_trend_score",
    "breakout_quality_score",
    "continuation_quality_score",
    "pullback_trigger_score",
    "price_position_score",
]

SIGNAL_BREAKDOWN_LABELS = {
    "macro_trend_score": "macro",
    "ema_structure_score": "ema",
    "momentum_score": "momentum",
    "sar_trend_score": "sar",
    "breakout_quality_score": "breakout",
    "continuation_quality_score": "continuation",
    "pullback_trigger_score": "pullback",
    "price_position_score": "price_pos",
}

LONG_PULLBACK_HIGH_SCORE_THRESHOLD = 25.0

EQUITY_LOG_COLUMNS = [
    "time",
    "symbol",
    "timeframe",
    "balance",
    "equity",
    "unrealized_pnl",
    "has_open_position",
    "peak_equity",
    "drawdown_pct",
    "return_pct_from_start",
    "realized_balance_return_pct",
    "mode",
    "state_source",
    "account_reset_this_bar",
    "account_reset_reason",
]

NEWS_DEBUG_COLUMNS = [
    "observation_time",
    "symbol",
    "recent_news_flag",
    "recent_high_impact_news",
    "recent_news_topics",
    "recent_news_symbol_relevance",
    "news_context_hint",
    "news_item_count_24h",
    "high_impact_news_count_24h",
    "top_news_title",
    "top_news_source",
    "top_news_link",
]

DEFAULT_SYMBOL_SPECS = [
    {
        "symbol": "BTC/USDT:USDT",
        "timeframe": TIMEFRAME,
        "enabled": True,
        "scan_rank": 1,
        "coin_class": "core",
        "enable_trading": True,
        "observer_only": False,
        "allow_long": True,
        "allow_short": True,
    },
    {
        "symbol": "ETH/USDT:USDT",
        "timeframe": TIMEFRAME,
        "enabled": True,
        "scan_rank": 2,
        "coin_class": "core",
        "enable_trading": True,
        "observer_only": False,
        "allow_long": True,
        "allow_short": False,
    },
    {
        "symbol": "SOL/USDT:USDT",
        "timeframe": TIMEFRAME,
        "enabled": True,
        "scan_rank": 3,
        "coin_class": "experimental",
        "enable_trading": True,
        "observer_only": True,
        "allow_long": True,
        "allow_short": False,
    },
]

STRATEGY_CONFIG: Dict[str, Any] = {
    "symbols": DEFAULT_SYMBOL_SPECS,
    "symbol_policy_overrides": {
        "BTC/USDT:USDT": {},
        "ETH/USDT:USDT": {},
        # To manually restore SOL trading later, set observer_only=False here.
        "SOL/USDT:USDT": {},
    },
    "indicator_params": {
        "ema_fast": EMA_FAST,
        "ema_slow": EMA_SLOW,
        "ema_macro": EMA_MACRO,
        "rsi_len": RSI_LEN,
        "atr_len": ATR_LEN,
        "adx_len": ADX_LEN,
        "sar_acceleration": 0.02,
        "sar_max_acceleration": 0.2,
    },
    "entry_filters": {
        "vol_min_atr_pct": VOL_MIN_ATR_PCT,
        "vol_max_atr_pct": VOL_MAX_ATR_PCT,
        "trend_threshold": TREND_THRESHOLD,
        "mixed_threshold": MIXED_THRESHOLD,
        "strong_adx": STRONG_ADX,
        "mixed_min_adx": 18.0,
        "mixed_min_breakout_quality_score": 20,
        "mixed_min_continuation_quality_score": 20,
        "mixed_max_warning_count": 2,
        "mixed_strong_breakout_quality_min": 22,
        "mixed_strong_continuation_quality_min": 26,
        "mixed_short_min_adx_strict": 23.5,
        "mixed_short_warning_max": 0,
        "mixed_short_follow_through_score_min": 34,
        "enable_mixed_low_atr_high_score_guard": True,
        "mixed_low_atr_high_score_min": 90,
        "base_min_breakout_quality_score": 12,
        "base_min_continuation_quality_score": 12,
        "short_trend_min_adx": 24.0,
        "short_mixed_min_adx": 21.0,
        "short_min_breakout_quality_score": 15,
        "short_min_continuation_quality_score": 20,
        "quality_body_strength_min": 0.35,
        "quality_close_location_min": 0.58,
        "quality_bar_range_atr_min": 0.45,
        "quality_bar_range_atr_max": 2.4,
        "quality_strong_label_min": 36,
        "quality_acceptable_label_min": 24,
        "strong_breakout_quality_min": 20,
        "strong_continuation_quality_min": 28,
        "strong_warning_max": 1,
        "acceptable_breakout_quality_min": 15,
        "acceptable_continuation_quality_min": 18,
        "acceptable_warning_max": 3,
        "long_mid_follow_through_recovery_ratio_min": 0.75,
        "long_follow_through_score_min": 17,
        "long_follow_through_close_high_min": 0.72,
        "long_follow_through_max_bar_range_atr": 1.35,
        "long_follow_through_max_two_bar_range_atr": 2.35,
        "short_body_strength_min": 0.42,
        "short_close_location_min": 0.62,
        "short_warning_max_trend": 2,
        "short_warning_max_mixed": 1,
        "short_trend_follow_through_continuation_min": 30,
        "short_mixed_follow_through_continuation_min": 35,
        "short_trend_follow_through_score_min": 20,
        "short_mixed_follow_through_score_min": 25,
        "enable_low_atr_short_extreme_score_guard": True,
        "low_atr_short_extreme_score_min": 100,
        "short_follow_through_max_bar_range_atr": 1.75,
        "enable_long_trend_chase_filter": ENABLE_LONG_TREND_CHASE_FILTER,
        "long_trend_max_ema20_extension_atr": LONG_TREND_MAX_EMA20_EXTENSION_ATR,
        "long_trend_max_ema20_extension_pct": LONG_TREND_MAX_EMA20_EXTENSION_PCT,
        "long_trend_max_bar_range_atr": LONG_TREND_MAX_BAR_RANGE_ATR,
        "long_trend_max_two_bar_range_atr": LONG_TREND_MAX_TWO_BAR_RANGE_ATR,
        "require_sar_trend_alignment": True,
    },
    "risk": {
        "risk_per_trade": RISK_PER_TRADE,
        "stop_atr_mult": STOP_ATR_MULT,
        "enable_atr_risk_budget": True,
        "atr_regime_low_pct": 0.0080,
        "atr_regime_high_pct": 0.0125,
        "low_atr_risk_budget_multiplier": 0.92,
        "normal_atr_risk_budget_multiplier": 1.00,
        "high_atr_risk_budget_multiplier": 0.88,
        "fee_rate": FEE_RATE,
        "slippage_rate": SLIPPAGE_RATE,
        "max_consecutive_losses": MAX_CONSECUTIVE_LOSSES,
        "loss_streak_pause_hours": LOSS_STREAK_PAUSE_HOURS,
        "max_drawdown_pct": MAX_DRAWDOWN_PCT,
        "drawdown_pause_hours": DRAWDOWN_PAUSE_HOURS,
        "daily_loss_limit_pct": 0.03,
    },
    "position_management": {
        "tp1_atr_mult": 1.5,
        "tp2_atr_mult": TAKE_ATR_MULT,
        "tp1_qty_fraction": 0.5,
        "breakeven_trigger_r": 1.0,
        "breakeven_offset_r": 0.0,
        "enable_sar_trailing": True,
        "sar_trailing_only_after_partial": True,
        "sar_buffer_atr": 0.15,
        "max_hold_hours": MAX_HOLD_HOURS,
    },
    # Additive execution-plan layer for semi-auto/manual execution only.
    # This extends the existing trade-plan preview without touching the
    # legacy observer / backtest execution flow or opening Binance orders.
    "execution_plan": {
        "account_capital": START_BALANCE,
        "account_equity": START_BALANCE,
        "margin_mode": "isolated",
        "default_leverage": 2.0,
        "max_leverage_by_symbol": {
            "BTC/USDT:USDT": 3.0,
            "ETH/USDT:USDT": 2.0,
            "SOL/USDT:USDT": 1.5,
        },
        "max_margin_usage_pct": 0.18,
        "max_notional_per_trade": START_BALANCE * 0.35,
        "allow_add_position": False,
        "allow_reduce_position": True,
        "allow_partial_take_profit": True,
        "planning_fee_rate": FEE_RATE,
        "planning_slippage_rate": SLIPPAGE_RATE,
        "execution_overlay_mode": "semi_auto_manual_execution_plan_only",
    },
    "market_state": {
        "range_adx_max": RANGE_ADX_MAX,
        "trend_adx_min": TREND_ADX_MIN,
        "states": {
            "trend": {
                "strategy_type": "trend_following",
                "allow_trades": True,
                "score_threshold": TREND_THRESHOLD,
                "strict_filters": False,
                "sar_alignment_required": True,
                "description": "trend state uses the core trend strategy",
            },
            "mixed": {
                "strategy_type": "trend_following_strict",
                "allow_trades": True,
                "score_threshold": MIXED_THRESHOLD,
                "strict_filters": True,
                "sar_alignment_required": True,
                "description": "mixed state uses stricter trend filters",
            },
            "range": {
                "strategy_type": "range_strategy_stub",
                "allow_trades": False,
                "score_threshold": None,
                "strict_filters": True,
                "sar_alignment_required": False,
                "description": "range strategy slot reserved for later phases",
            },
        },
    },
}

ACTIVE_SYMBOL_OVERRIDE: Optional[Dict[str, Any]] = None

# ------------------------
# Helpers
# ------------------------


def utc_now_str() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S UTC")


def to_iso(ts: pd.Timestamp) -> str:
    if ts.tzinfo is None:
        ts = ts.tz_localize("UTC")
    else:
        ts = ts.tz_convert("UTC")
    return ts.strftime("%Y-%m-%d %H:%M:%S")


def read_csv_safe(path: str) -> pd.DataFrame:
    if not os.path.exists(path):
        return pd.DataFrame()
    try:
        return pd.read_csv(path)
    except Exception:
        return pd.DataFrame()


def row_key_mask(df: pd.DataFrame, row: Dict[str, Any], key_cols: List[str]) -> pd.Series:
    mask = pd.Series([True] * len(df), index=df.index)
    for key_col in key_cols:
        if key_col not in df.columns:
            return pd.Series([False] * len(df), index=df.index)
        key_value = str(row.get(key_col, ""))
        mask &= df[key_col].astype(str) == key_value
    return mask


def upsert_row(csv_path: str, row: Dict[str, Any], key_col: Any) -> None:
    df = read_csv_safe(csv_path)
    row_df = pd.DataFrame([row])
    key_cols = [key_col] if isinstance(key_col, str) else [str(item) for item in key_col]

    if df.empty:
        row_df.to_csv(csv_path, index=False)
        return

    if any(col not in df.columns for col in key_cols):
        combined = pd.concat([df, row_df], ignore_index=True)
        combined.to_csv(csv_path, index=False)
        return

    match_mask = row_key_mask(df, row, key_cols)
    if bool(match_mask.any()):
        existing = df[~match_mask].copy()
        combined = pd.concat([existing, row_df], ignore_index=True, sort=False)
        combined.to_csv(csv_path, index=False)
    else:
        combined = pd.concat([df, row_df], ignore_index=True)
        combined.to_csv(csv_path, index=False)


def upsert_record_in_df(df: pd.DataFrame, row: Dict[str, Any], key_col: Any) -> pd.DataFrame:
    row_df = pd.DataFrame([row])
    key_cols = [key_col] if isinstance(key_col, str) else [str(item) for item in key_col]
    if df.empty:
        return row_df

    if any(col not in df.columns for col in key_cols):
        return pd.concat([df, row_df], ignore_index=True, sort=False)

    match_mask = row_key_mask(df, row, key_cols)
    existing = df[~match_mask].copy()
    return pd.concat([existing, row_df], ignore_index=True, sort=False)


def ensure_dir(path: str) -> None:
    os.makedirs(path, exist_ok=True)


def archive_legacy_file_snapshot(path: str, reason: str) -> Optional[str]:
    if not os.path.exists(path) or os.path.getsize(path) == 0:
        return None

    ensure_dir(LEGACY_ARCHIVE_DIR)
    stamp = datetime.now(timezone.utc).strftime("%Y%m%d_%H%M%S")
    base = os.path.basename(path)
    name, ext = os.path.splitext(base)
    archive_path = os.path.join(LEGACY_ARCHIVE_DIR, f"{name}_{reason}_{stamp}{ext or '.bak'}")
    shutil.copy2(path, archive_path)

    note_path = os.path.join(LEGACY_ARCHIVE_DIR, "cleanup_notes.txt")
    with open(note_path, "a", encoding="utf-8") as f:
        f.write(
            f"{utc_now_str()} archived {path} -> {archive_path} "
            f"(reason={reason})\n"
        )
    return archive_path


def append_row(csv_path: str, row: Dict[str, Any]) -> None:
    df = read_csv_safe(csv_path)
    row_df = pd.DataFrame([row])
    if df.empty:
        row_df.to_csv(csv_path, index=False)
    else:
        combined = pd.concat([df, row_df], ignore_index=True)
        combined.to_csv(csv_path, index=False)


def ensure_csv_schema(csv_path: str, columns: List[str]) -> None:
    if not os.path.exists(csv_path):
        pd.DataFrame(columns=columns).to_csv(csv_path, index=False)
        return

    df = read_csv_safe(csv_path)
    if df.empty and os.path.getsize(csv_path) == 0:
        pd.DataFrame(columns=columns).to_csv(csv_path, index=False)
        return

    changed = False
    for col in columns:
        if col not in df.columns:
            df[col] = np.nan
            changed = True

    ordered_cols = list(dict.fromkeys(list(df.columns) + [c for c in columns if c not in df.columns]))
    if changed or ordered_cols != list(df.columns):
        df = df.reindex(columns=ordered_cols)
        df.to_csv(csv_path, index=False)


def fmt_num(x: Optional[float], digits: int = 2) -> str:
    if x is None or (isinstance(x, float) and (math.isnan(x) or math.isinf(x))):
        return "N/A"
    return f"{x:.{digits}f}"


def yes_no(value: bool) -> str:
    return "YES" if value else "NO"


def parse_toggle_override(value: Optional[str]) -> Optional[bool]:
    if value is None:
        return None
    normalized = str(value).strip().lower()
    if normalized in {"on", "true", "1", "yes"}:
        return True
    if normalized in {"off", "false", "0", "no"}:
        return False
    raise ValueError(f"Unsupported toggle override: {value}")


def apply_long_trend_chase_filter_overrides(
    ema_enabled: Optional[str] = None,
    bar_expansion_enabled: Optional[str] = None,
) -> None:
    global LONG_TREND_CHASE_FILTER_EMA_ENABLED
    global LONG_TREND_CHASE_FILTER_BAR_EXPANSION_ENABLED

    ema_override = parse_toggle_override(ema_enabled)
    bar_override = parse_toggle_override(bar_expansion_enabled)

    if ema_override is not None:
        LONG_TREND_CHASE_FILTER_EMA_ENABLED = ema_override
    if bar_override is not None:
        LONG_TREND_CHASE_FILTER_BAR_EXPANSION_ENABLED = bar_override


def apply_pullback_score_overrides(
    long_enabled: Optional[str] = None,
    short_enabled: Optional[str] = None,
) -> None:
    global LONG_PULLBACK_SCORE_ENABLED
    global SHORT_PULLBACK_SCORE_ENABLED

    long_override = parse_toggle_override(long_enabled)
    short_override = parse_toggle_override(short_enabled)

    if long_override is not None:
        LONG_PULLBACK_SCORE_ENABLED = long_override
    if short_override is not None:
        SHORT_PULLBACK_SCORE_ENABLED = short_override


def parse_utc_timestamp(value: Any) -> Optional[pd.Timestamp]:
    if value is None or value == "":
        return None
    try:
        ts = pd.Timestamp(value)
    except Exception:
        return None
    if ts.tzinfo is None:
        return ts.tz_localize("UTC")
    return ts.tz_convert("UTC")


def normalize_gate_reason(reason: str) -> str:
    reason = str(reason).strip()
    if reason.startswith("paused_until_") and reason.endswith("UTC"):
        return "risk_guard_pause"
    return reason


def enabled_symbol_specs() -> List[Dict[str, Any]]:
    specs = [spec for spec in STRATEGY_CONFIG["symbols"] if spec.get("enabled", True)]
    return sorted(specs, key=lambda item: (int(item.get("scan_rank", 999)), str(item.get("symbol", ""))))


def set_active_symbol_spec(spec: Optional[Dict[str, Any]]) -> None:
    global ACTIVE_SYMBOL_OVERRIDE
    ACTIVE_SYMBOL_OVERRIDE = dict(spec) if spec is not None else None


def symbol_policy_for_spec(spec: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    target_spec = spec if spec is not None else active_symbol_spec()
    symbol = str(target_spec.get("symbol", ""))
    override = dict(STRATEGY_CONFIG.get("symbol_policy_overrides", {}).get(symbol, {}))
    enable_trading = bool(override.get("enable_trading", target_spec.get("enable_trading", True)))
    observer_only = bool(override.get("observer_only", target_spec.get("observer_only", False)))
    allow_long = bool(override.get("allow_long", target_spec.get("allow_long", True)))
    allow_short = bool(override.get("allow_short", target_spec.get("allow_short", True)))
    return {
        "enable_trading": enable_trading,
        "observer_only": observer_only,
        "allow_long": allow_long,
        "allow_short": allow_short,
        "override_applied": bool(override),
    }


def symbol_policy_summary_text(
    spec: Optional[Dict[str, Any]] = None,
    graduation_status: Optional[Dict[str, Any]] = None,
) -> str:
    target_spec = spec if spec is not None else active_symbol_spec()
    policy = symbol_policy_for_spec(target_spec)
    graduation_status = dict(graduation_status or {})
    posture = effective_policy_posture_for_spec(
        target_spec,
        policy=policy,
        graduation_status=graduation_status,
    )
    graduation_locks = (
        list(graduation_status.get("policy_lock_reasons", []) or [])
        or conservative_policy_lock_reasons(target_spec, policy)
    )
    return (
        f"observer_only={yes_no((not policy['enable_trading']) or policy['observer_only'])}, "
        f"allow_long={yes_no(policy['allow_long'])}, "
        f"allow_short={yes_no(policy['allow_short'])}, "
        f"coin_class={coin_class_for_spec(target_spec)}, "
        f"policy_posture={posture}, "
        f"graduation_locks={'|'.join(graduation_locks) if graduation_locks else 'none'}"
    )


def snapshot_symbol_policy_overrides() -> Dict[str, Dict[str, Any]]:
    return copy.deepcopy(STRATEGY_CONFIG.get("symbol_policy_overrides", {}))


def restore_symbol_policy_overrides(snapshot: Dict[str, Dict[str, Any]]) -> None:
    STRATEGY_CONFIG["symbol_policy_overrides"] = copy.deepcopy(snapshot)


def set_symbol_policy_override(symbol: str, override_updates: Dict[str, Any]) -> None:
    overrides = copy.deepcopy(STRATEGY_CONFIG.get("symbol_policy_overrides", {}))
    target = dict(overrides.get(symbol, {}))
    target.update(override_updates)
    overrides[symbol] = target
    STRATEGY_CONFIG["symbol_policy_overrides"] = overrides


def active_symbol_spec() -> Dict[str, Any]:
    if ACTIVE_SYMBOL_OVERRIDE is not None:
        return ACTIVE_SYMBOL_OVERRIDE
    specs = enabled_symbol_specs()
    if specs:
        return specs[0]
    return STRATEGY_CONFIG["symbols"][0]


def indicator_config() -> Dict[str, Any]:
    return STRATEGY_CONFIG["indicator_params"]


def entry_filter_config() -> Dict[str, Any]:
    return STRATEGY_CONFIG["entry_filters"]


def risk_config() -> Dict[str, Any]:
    return STRATEGY_CONFIG["risk"]


def position_management_config() -> Dict[str, Any]:
    return STRATEGY_CONFIG["position_management"]


def execution_plan_config() -> Dict[str, Any]:
    return STRATEGY_CONFIG["execution_plan"]


def market_state_config() -> Dict[str, Any]:
    return STRATEGY_CONFIG["market_state"]


def strategy_profile_for_state(market: str) -> Dict[str, Any]:
    states = market_state_config()["states"]
    return dict(states.get(market, states["mixed"]))


def configured_symbol_specs() -> List[Dict[str, Any]]:
    return sorted(
        STRATEGY_CONFIG["symbols"],
        key=lambda item: (int(item.get("scan_rank", 999)), str(item.get("symbol", ""))),
    )


def symbol_spec_for_symbol(symbol: str) -> Optional[Dict[str, Any]]:
    for spec in configured_symbol_specs():
        if str(spec.get("symbol")) == str(symbol):
            return dict(spec)
    return None


def merge_nested_dict(base: Dict[str, Any], updates: Dict[str, Any]) -> Dict[str, Any]:
    merged = copy.deepcopy(base)
    for key, value in dict(updates or {}).items():
        if isinstance(value, dict) and isinstance(merged.get(key), dict):
            merged[key] = merge_nested_dict(dict(merged.get(key, {})), value)
        else:
            merged[key] = value
    return merged


def coin_class_for_spec(spec: Optional[Dict[str, Any]] = None) -> str:
    target_spec = spec if spec is not None else active_symbol_spec()
    symbol = str(target_spec.get("symbol", ""))
    override = dict(STRATEGY_CONFIG.get("symbol_policy_overrides", {}).get(symbol, {}))
    label = str(
        override.get(
            "coin_class",
            target_spec.get("coin_class", DEFAULT_COIN_CLASS_BY_SYMBOL.get(symbol, "candidate")),
        )
    ).strip().lower()
    if label not in SUPPORTED_COIN_CLASSES:
        return "candidate"
    return label


def conservative_policy_lock_reasons(
    spec: Optional[Dict[str, Any]] = None,
    policy: Optional[Dict[str, Any]] = None,
) -> List[str]:
    target_spec = spec if spec is not None else active_symbol_spec()
    policy = dict(policy or symbol_policy_for_spec(target_spec))
    symbol = str(target_spec.get("symbol", ""))
    reasons: List[str] = []
    if symbol == "ETH/USDT:USDT" and not bool(policy.get("allow_short", True)):
        reasons.append("eth_short_locked_until_short_side_graduates")
    if symbol == "SOL/USDT:USDT" and bool(policy.get("observer_only", False)):
        reasons.append("sol_observer_only_until_coin_graduates")
    if not bool(policy.get("enable_trading", True)):
        reasons.append("manual_enable_trading_off")
    if not bool(policy.get("allow_long", True)):
        reasons.append("long_side_manually_locked")
    if not bool(policy.get("allow_short", True)):
        reasons.append("short_side_manually_locked")
    return normalize_reason_list(reasons)


def effective_policy_posture_for_spec(
    spec: Optional[Dict[str, Any]] = None,
    policy: Optional[Dict[str, Any]] = None,
    graduation_status: Optional[Dict[str, Any]] = None,
) -> str:
    graduation_status = dict(graduation_status or {})
    posture = str(graduation_status.get("effective_policy_posture") or "").strip()
    if posture:
        return posture

    target_spec = spec if spec is not None else active_symbol_spec()
    policy = dict(policy or symbol_policy_for_spec(target_spec))
    if not bool(target_spec.get("enabled", True)) or not bool(policy.get("enable_trading", True)):
        return "disabled_until_manual_review"
    if bool(policy.get("observer_only", False)):
        return "observer_only_until_coin_graduates"
    if bool(policy.get("allow_long", True)) and not bool(policy.get("allow_short", True)):
        return "long_only_until_short_side_graduates"
    if not bool(policy.get("allow_long", True)) and bool(policy.get("allow_short", True)):
        return "short_only_until_long_side_graduates"
    return "shared_skeleton_open_subject_to_graduation"


def symbol_policy_snapshot_for_spec(
    spec: Optional[Dict[str, Any]] = None,
    graduation_status: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    target_spec = spec if spec is not None else active_symbol_spec()
    policy = symbol_policy_for_spec(target_spec)
    graduation_status = dict(graduation_status or {})
    lifecycle_stage = graduation_status.get("coin", {}).get("stage") or default_lifecycle_stage_for_spec(target_spec)
    return {
        "enable_trading": bool(policy.get("enable_trading", True)),
        "observer_only": bool(policy.get("observer_only", False)),
        "allow_long": bool(policy.get("allow_long", True)),
        "allow_short": bool(policy.get("allow_short", True)),
        "summary": symbol_policy_summary_text(target_spec, graduation_status=graduation_status),
        "coin_class": coin_class_for_spec(target_spec),
        "override_applied": bool(policy.get("override_applied", False)),
        "lifecycle_stage": lifecycle_stage,
        "graduation_guardrails": conservative_policy_lock_reasons(target_spec, policy),
        "graduation_overlay_mode": "additive_policy_overlay",
    }


def default_lifecycle_stage_for_spec(spec: Optional[Dict[str, Any]] = None) -> str:
    target_spec = spec if spec is not None else active_symbol_spec()
    policy = symbol_policy_for_spec(target_spec)
    if not bool(target_spec.get("enabled", True)) or not bool(policy.get("enable_trading", True)):
        return "disabled"
    if bool(policy.get("observer_only", False)):
        return "observing"
    if bool(policy.get("allow_long", True)) or bool(policy.get("allow_short", True)):
        return "paper"
    return "discovered"


def default_layer_health(status: str = "healthy", note: str = "pending_review") -> Dict[str, Any]:
    return {
        "status": status,
        "note": note,
        "sample_count": 0,
        "profit_factor": None,
        "net_pnl": 0.0,
        "early_failure_rate": None,
    }


def default_symbol_profile_status() -> Dict[str, Any]:
    return {
        "status": "sample_building",
        "summary": "profile pending",
        "sample_count": 0,
        "preferred_directions": [],
        "preferred_regimes": [],
        "common_failure_patterns": [],
        "common_reject_reasons": [],
        "coin_profile": {},
        "direction_profiles": {},
        "regime_profiles": {},
    }


def default_graduation_track(stage: str = "observing") -> Dict[str, Any]:
    return {
        "stage": stage,
        "qualified": False,
        "reason": "sample_building",
        "sample_count": 0,
        "observation_bars": 0,
        "win_rate": None,
        "net_pnl": 0.0,
        "profit_factor": None,
        "max_drawdown_pct": None,
        "early_failure_rate": None,
        "consecutive_loss_risk": "unknown",
    }


def default_graduation_status_for_spec(spec: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    stage = default_lifecycle_stage_for_spec(spec)
    return {
        "coin": default_graduation_track(stage=stage),
        "directions": {
            "LONG": default_graduation_track(stage="observing"),
            "SHORT": default_graduation_track(stage="observing"),
        },
        "regimes": {
            "trend": default_graduation_track(stage="observing"),
            "mixed": default_graduation_track(stage="observing"),
            "range": default_graduation_track(stage="observing"),
        },
        "effective_policy_posture": "pre_graduation_conservative",
        "policy_lock_reasons": [],
        "last_review_time": None,
    }


def default_symbol_factor_health_status() -> Dict[str, Any]:
    return {
        "status": "healthy",
        "summary": "layered factor health pending",
        "global": default_layer_health(status="healthy", note="global monitor pending"),
        "coin": default_layer_health(status="healthy", note="coin monitor pending"),
        "directions": {
            "LONG": default_layer_health(status="healthy", note="direction monitor pending"),
            "SHORT": default_layer_health(status="healthy", note="direction monitor pending"),
        },
        "regimes": {
            "trend": default_layer_health(status="healthy", note="regime monitor pending"),
            "mixed": default_layer_health(status="healthy", note="regime monitor pending"),
            "range": default_layer_health(status="healthy", note="regime monitor pending"),
        },
        "top_issue": "none",
    }


def default_symbol_risk_layer_status() -> Dict[str, Any]:
    return {
        "global": "healthy",
        "coin": "healthy",
        "direction": {
            "LONG": "healthy",
            "SHORT": "healthy",
        },
        "regime": {
            "trend": "healthy",
            "mixed": "healthy",
            "range": "healthy",
        },
        "summary": "existing risk guard retained; additive layered review pending",
    }


def default_account_state_fields() -> Dict[str, Any]:
    return {
        "balance": START_BALANCE,
        "peak_balance": START_BALANCE,
        "consecutive_losses": 0,
        "daily_realized_pnl": 0.0,
        "daily_pnl_date": None,
        "daily_loss_limit_hit": False,
        "recent_loss_streak_hit": False,
        "market_state_block": False,
        "strategy_pause_reason": None,
        "paused_until": None,
        "pause_reason": None,
        "open_position": None,
        "last_processed_time": None,
        "trade_id_seq": 1,
        "last_management_event": None,
        "last_management_event_time": None,
        "latest_trade_plan_preview": None,
        "latest_trade_plan_time": None,
    }


def default_symbol_runtime_overlay(spec: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    target_spec = spec if spec is not None else active_symbol_spec()
    lifecycle_stage = default_lifecycle_stage_for_spec(target_spec)
    graduation_status = default_graduation_status_for_spec(target_spec)
    return {
        "symbol": str(target_spec.get("symbol", "")),
        "enabled": bool(target_spec.get("enabled", True)),
        "scan_rank": int(target_spec.get("scan_rank", 999) or 999),
        "current_pool": MARKET_SCAN_POOL,
        "pool_enter_reason": "bootstrap_default",
        "last_pool_transition_time": None,
        "last_pool_reject_reason": None,
        "coin_class": coin_class_for_spec(target_spec),
        "lifecycle_stage": lifecycle_stage,
        "policy_snapshot": symbol_policy_snapshot_for_spec(target_spec, graduation_status=graduation_status),
        "profile_status": default_symbol_profile_status(),
        "factor_health_status": default_symbol_factor_health_status(),
        "graduation_status": graduation_status,
        "risk_layer_status": default_symbol_risk_layer_status(),
        "pool_transition_log": [],
        "last_scan_snapshot": {},
        "last_tradable_snapshot": {},
        "last_scheduler_snapshot": {},
    }


def default_state_for_spec(spec: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    target_spec = spec if spec is not None else active_symbol_spec()
    return merge_nested_dict(default_symbol_runtime_overlay(target_spec), default_account_state_fields())


def default_pool_state() -> Dict[str, Any]:
    return {
        MARKET_SCAN_POOL: [],
        CANDIDATE_POOL: [],
        TRADABLE_POOL: [],
        ACTIVE_POSITION_POOL: [],
        "pool_transition_log": [],
        "last_pool_summary": {},
        "last_scan_summary": {},
        "last_tradable_summary": {},
        "last_scheduler_plan": {},
        "last_updated": None,
        "scan_logic_version": SCAN_LOGIC_VERSION,
    }


def default_research_guardrail_state() -> Dict[str, Any]:
    return {
        "research_system_dir": RESEARCH_SYSTEM_DIR,
        "rd_agent_scope": "research_system_only",
        "rd_agent_direct_main_system_writes_allowed": False,
        "research_result_ingress": "proposal_report_patch_suggestion_only",
        "approval_required_before_main_system_change": True,
    }


def default_system_stability_monitor_state() -> Dict[str, Any]:
    return {
        "system_warning_today": False,
        "system_warning_streak_days": 0,
        "warning_reasons": [],
        "last_evaluated_at": None,
        "last_evaluated_mode": None,
        "last_net_pnl": None,
        "last_profit_factor": None,
        "last_eth_long_early_failure_rate": None,
        "last_factor_monitor_flags": {
            "replace_candidate_factors": [],
            "likely_noisy_factors": [],
            "weakening_recently_factors": [],
        },
        "last_warning_signature": None,
    }


def upgrade_symbol_state_structure(state: Dict[str, Any], spec: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    target_spec = spec if spec is not None else symbol_spec_for_symbol(str(state.get("symbol", "")))
    if target_spec is None:
        symbol = str(state.get("symbol", ""))
        target_spec = {
            "symbol": symbol,
            "enabled": True,
            "scan_rank": 999,
            "timeframe": TIMEFRAME,
            "coin_class": DEFAULT_COIN_CLASS_BY_SYMBOL.get(symbol, "candidate"),
            "enable_trading": True,
            "observer_only": False,
            "allow_long": True,
            "allow_short": True,
        }

    upgraded = merge_nested_dict(default_state_for_spec(target_spec), state)
    upgraded = merge_nested_dict(default_symbol_runtime_overlay(target_spec), upgraded)
    upgraded["symbol"] = str(target_spec.get("symbol", upgraded.get("symbol", "")))
    upgraded["enabled"] = bool(target_spec.get("enabled", upgraded.get("enabled", True)))
    upgraded["scan_rank"] = int(target_spec.get("scan_rank", upgraded.get("scan_rank", 999)) or 999)
    upgraded["coin_class"] = coin_class_for_spec(target_spec)
    upgraded["lifecycle_stage"] = str(upgraded.get("lifecycle_stage") or default_lifecycle_stage_for_spec(target_spec))
    existing_policy_snapshot = dict(upgraded.get("policy_snapshot", {}) or {})
    canonical_policy_snapshot = symbol_policy_snapshot_for_spec(
        target_spec,
        graduation_status=upgraded.get("graduation_status", {}),
    )
    upgraded["policy_snapshot"] = merge_nested_dict(
        existing_policy_snapshot,
        canonical_policy_snapshot,
    )
    upgraded["policy_snapshot"]["coin_class"] = upgraded["coin_class"]
    preview = dict(upgraded.get("latest_trade_plan_preview", {}) or {})
    if preview:
        preview["symbol"] = str(target_spec.get("symbol", preview.get("symbol", "")))
        preview["planned_policy_context"] = symbol_policy_summary_text(
            target_spec,
            graduation_status=upgraded.get("graduation_status", {}),
        )
        upgraded["latest_trade_plan_preview"] = preview
    transition_log = list(upgraded.get("pool_transition_log", []) or [])
    upgraded["pool_transition_log"] = transition_log[-POOL_TRANSITION_LOG_LIMIT:]
    return upgraded


def upgrade_pool_state_structure(pool_state: Dict[str, Any]) -> Dict[str, Any]:
    upgraded = merge_nested_dict(default_pool_state(), dict(pool_state or {}))
    for pool_name in POOL_NAMES:
        upgraded[pool_name] = list(upgraded.get(pool_name, []) or [])
    upgraded["pool_transition_log"] = list(upgraded.get("pool_transition_log", []) or [])[-POOL_TRANSITION_LOG_LIMIT:]
    return upgraded


def upgrade_state_store_structure(store: Dict[str, Any]) -> Dict[str, Any]:
    upgraded = merge_nested_dict(default_state_store(), dict(store or {}))
    upgraded["version"] = "v4_multi_symbol_pools"
    upgraded["pool_state"] = upgrade_pool_state_structure(dict(upgraded.get("pool_state", {}) or {}))
    upgraded["research_guardrails"] = merge_nested_dict(
        default_research_guardrail_state(),
        dict(upgraded.get("research_guardrails", {}) or {}),
    )
    upgraded["system_stability_monitor"] = merge_nested_dict(
        default_system_stability_monitor_state(),
        dict(upgraded.get("system_stability_monitor", {}) or {}),
    )
    upgraded["module_inventory"] = merge_nested_dict(
        MODULE_CLASSIFICATION,
        dict(upgraded.get("module_inventory", {}) or {}),
    )
    upgraded.setdefault("symbol_states", {})
    for spec in configured_symbol_specs():
        symbol = str(spec.get("symbol", ""))
        upgraded["symbol_states"][symbol] = upgrade_symbol_state_structure(
            dict(upgraded["symbol_states"].get(symbol, {}) or {}),
            spec=spec,
        )
    return upgraded


def binance_futures_stream_symbol(symbol: str) -> str:
    return str(symbol).upper().replace("/", "").replace(":USDT", "").lower()


def realtime_default_observation(symbol: str) -> Dict[str, Any]:
    return {
        "symbol": symbol,
        "realtime_last_price": np.nan,
        "realtime_price_change_1m": np.nan,
        "realtime_price_change_3m": np.nan,
        "realtime_trade_count_1m": 0,
        "realtime_trade_count_3m": 0,
        "realtime_quote_volume_1m": 0.0,
        "realtime_quote_volume_3m": 0.0,
        "realtime_activity_label": "unavailable",
        "realtime_activity_score": 0.0,
        "realtime_breakout_watch": False,
        "realtime_status": "unavailable",
    }


def realtime_activity_text(observation: Optional[Dict[str, Any]]) -> str:
    item = dict(observation or {})
    label = str(item.get("realtime_activity_label") or "unavailable")
    status = str(item.get("realtime_status") or "unavailable")
    if status in {"live", "unavailable"}:
        return label
    return f"{label} [{status}]"


def _realtime_prune_trade_window(trade_window: deque, now_ms: int) -> None:
    cutoff_ms = now_ms - (REALTIME_OBSERVER_WINDOW_3M_SECONDS * 1000)
    while trade_window and int(trade_window[0].get("ts", 0) or 0) < cutoff_ms:
        trade_window.popleft()


def _realtime_window_metrics(
    trade_window: deque,
    now_ms: int,
    window_seconds: int,
) -> Dict[str, Any]:
    cutoff_ms = now_ms - (window_seconds * 1000)
    relevant = [event for event in trade_window if int(event.get("ts", 0) or 0) >= cutoff_ms]
    trade_count = len(relevant)
    quote_volume = float(sum(float(event.get("quote_volume", 0.0) or 0.0) for event in relevant))

    if trade_count >= 2:
        start_price = float(relevant[0].get("price", 0.0) or 0.0)
        end_price = float(relevant[-1].get("price", 0.0) or 0.0)
        if start_price > 0:
            price_change_pct = ((end_price / start_price) - 1.0) * 100.0
        else:
            price_change_pct = np.nan
    else:
        price_change_pct = np.nan

    return {
        "trade_count": trade_count,
        "quote_volume": quote_volume,
        "price_change_pct": price_change_pct,
    }


def _ws_read_exact(reader: Any, size: int) -> bytes:
    chunks: List[bytes] = []
    remaining = size
    while remaining > 0:
        chunk = reader.read(remaining)
        if not chunk:
            raise ConnectionError("Binance WebSocket closed unexpectedly.")
        chunks.append(chunk)
        remaining -= len(chunk)
    return b"".join(chunks)


def _ws_send_frame(sock: socket.socket, opcode: int, payload: bytes = b"") -> None:
    first_byte = 0x80 | (opcode & 0x0F)
    payload_length = len(payload)
    mask_key = os.urandom(4)

    if payload_length < 126:
        header = bytes([first_byte, 0x80 | payload_length])
    elif payload_length < (1 << 16):
        header = bytes([first_byte, 0x80 | 126]) + struct.pack("!H", payload_length)
    else:
        header = bytes([first_byte, 0x80 | 127]) + struct.pack("!Q", payload_length)

    masked_payload = bytes(payload[i] ^ mask_key[i % 4] for i in range(payload_length))
    sock.sendall(header + mask_key + masked_payload)


def _open_binance_combined_stream(stream_names: List[str]) -> Tuple[socket.socket, Any]:
    if not stream_names:
        raise ValueError("No Binance stream names provided.")

    path = "/stream?streams=" + "/".join(stream_names)
    sec_key = base64.b64encode(os.urandom(16)).decode("ascii")
    expected_accept = base64.b64encode(
        hashlib.sha1(
            (sec_key + "258EAFA5-E914-47DA-95CA-C5AB0DC85B11").encode("utf-8")
        ).digest()
    ).decode("ascii")

    raw_sock = socket.create_connection(
        (BINANCE_FUTURES_WS_HOST, BINANCE_FUTURES_WS_PORT),
        timeout=REALTIME_OBSERVER_SOCKET_TIMEOUT,
    )
    ssl_context = ssl.create_default_context()
    sock = ssl_context.wrap_socket(raw_sock, server_hostname=BINANCE_FUTURES_WS_HOST)
    sock.settimeout(REALTIME_OBSERVER_SOCKET_TIMEOUT)
    reader = sock.makefile("rb")

    request = (
        f"GET {path} HTTP/1.1\r\n"
        f"Host: {BINANCE_FUTURES_WS_HOST}\r\n"
        "Upgrade: websocket\r\n"
        "Connection: Upgrade\r\n"
        f"Sec-WebSocket-Key: {sec_key}\r\n"
        "Sec-WebSocket-Version: 13\r\n"
        "\r\n"
    )
    sock.sendall(request.encode("utf-8"))

    header_bytes = bytearray()
    while b"\r\n\r\n" not in header_bytes:
        header_bytes.extend(_ws_read_exact(reader, 1))
        if len(header_bytes) > 65536:
            raise RuntimeError("Binance WebSocket handshake header too large.")

    header_text = header_bytes.decode("utf-8", errors="replace")
    if " 101 " not in header_text:
        raise RuntimeError(f"Binance WebSocket handshake failed: {header_text.splitlines()[0]}")
    if f"sec-websocket-accept: {expected_accept}".lower() not in header_text.lower():
        raise RuntimeError("Binance WebSocket accept header mismatch.")

    return sock, reader


def _receive_binance_text_frame(sock: socket.socket, reader: Any) -> Optional[str]:
    while True:
        first_two = _ws_read_exact(reader, 2)
        first_byte, second_byte = first_two[0], first_two[1]
        opcode = first_byte & 0x0F
        masked = (second_byte & 0x80) != 0
        payload_length = second_byte & 0x7F

        if payload_length == 126:
            payload_length = struct.unpack("!H", _ws_read_exact(reader, 2))[0]
        elif payload_length == 127:
            payload_length = struct.unpack("!Q", _ws_read_exact(reader, 8))[0]

        mask_key = _ws_read_exact(reader, 4) if masked else b""
        payload = _ws_read_exact(reader, payload_length) if payload_length else b""

        if masked:
            payload = bytes(payload[i] ^ mask_key[i % 4] for i in range(payload_length))

        if opcode == 0x8:
            return None
        if opcode == 0x9:
            _ws_send_frame(sock, 0xA, payload)
            continue
        if opcode == 0xA:
            continue
        if opcode != 0x1:
            continue
        return payload.decode("utf-8", errors="replace")


def fetch_realtime_trade_bootstrap(symbol_specs: List[Dict[str, Any]]) -> Dict[str, List[Dict[str, Any]]]:
    exchange = ccxt.binanceusdm({"enableRateLimit": True})
    now_ms = int(time.time() * 1000)
    cutoff_ms = now_ms - (REALTIME_OBSERVER_WINDOW_3M_SECONDS * 1000)
    bootstrap: Dict[str, List[Dict[str, Any]]] = {spec["symbol"]: [] for spec in symbol_specs}

    try:
        for spec in symbol_specs:
            symbol = spec["symbol"]
            try:
                trades = exchange.fetch_trades(symbol, limit=REALTIME_OBSERVER_BOOTSTRAP_LIMIT)
            except Exception:
                continue

            events: List[Dict[str, Any]] = []
            for trade in trades:
                trade_ts = int(trade.get("timestamp") or 0)
                price = float(trade.get("price") or 0.0)
                amount = float(trade.get("amount") or 0.0)
                quote_volume = float(trade.get("cost") or 0.0)
                if quote_volume <= 0 and price > 0 and amount > 0:
                    quote_volume = price * amount
                if trade_ts < cutoff_ms or price <= 0:
                    continue
                events.append(
                    {
                        "ts": trade_ts,
                        "price": price,
                        "quote_volume": quote_volume,
                    }
                )
            bootstrap[symbol] = sorted(events, key=lambda item: int(item["ts"]))
    finally:
        close_fn = getattr(exchange, "close", None)
        if callable(close_fn):
            try:
                close_fn()
            except Exception:
                pass

    return bootstrap


def collect_binance_realtime_observation(
    symbol_specs: List[Dict[str, Any]],
    duration_seconds: float = REALTIME_OBSERVER_STREAM_SECONDS,
) -> Dict[str, Dict[str, Any]]:
    observations = {
        spec["symbol"]: realtime_default_observation(spec["symbol"])
        for spec in symbol_specs
    }
    if not symbol_specs:
        return observations

    trade_windows: Dict[str, deque] = {
        spec["symbol"]: deque()
        for spec in symbol_specs
    }
    bootstrap = fetch_realtime_trade_bootstrap(symbol_specs)
    for symbol, events in bootstrap.items():
        for event in events:
            trade_windows[symbol].append(event)
        if events:
            observations[symbol]["realtime_last_price"] = float(events[-1]["price"])
            observations[symbol]["realtime_status"] = "bootstrap_only"

    stream_lookup = {
        binance_futures_stream_symbol(spec["symbol"]).upper(): spec["symbol"]
        for spec in symbol_specs
    }
    stream_names: List[str] = []
    for spec in symbol_specs:
        stream_symbol = binance_futures_stream_symbol(spec["symbol"])
        stream_names.append(f"{stream_symbol}@miniTicker")
        stream_names.append(f"{stream_symbol}@aggTrade")

    sock: Optional[socket.socket] = None
    reader: Any = None
    try:
        sock, reader = _open_binance_combined_stream(stream_names)
        deadline = time.monotonic() + max(float(duration_seconds), 0.0)
        while time.monotonic() < deadline:
            try:
                message = _receive_binance_text_frame(sock, reader)
            except (socket.timeout, TimeoutError):
                continue
            except OSError as exc:
                if "timed out" in str(exc).lower():
                    continue
                break
            except Exception:
                break

            if not message:
                continue
            try:
                payload = json.loads(message)
            except Exception:
                continue

            data = payload.get("data", payload)
            symbol_key = str(data.get("s") or "").upper()
            symbol = stream_lookup.get(symbol_key)
            if symbol is None:
                stream_name = str(payload.get("stream") or "")
                symbol = stream_lookup.get(stream_name.split("@", 1)[0].upper())
            if symbol is None:
                continue

            event_type = str(data.get("e") or "")
            event_time_ms = int(data.get("E") or data.get("T") or int(time.time() * 1000))
            observations[symbol]["realtime_status"] = "live"

            if event_type == "aggTrade":
                price = float(data.get("p") or 0.0)
                qty = float(data.get("q") or 0.0)
                if price > 0:
                    trade_windows[symbol].append(
                        {
                            "ts": int(data.get("T") or event_time_ms),
                            "price": price,
                            "quote_volume": price * qty,
                        }
                    )
                    observations[symbol]["realtime_last_price"] = price
                    _realtime_prune_trade_window(trade_windows[symbol], event_time_ms)
            elif event_type == "24hrMiniTicker":
                last_price = float(data.get("c") or 0.0)
                if last_price > 0:
                    observations[symbol]["realtime_last_price"] = last_price
    finally:
        if sock is not None:
            try:
                _ws_send_frame(sock, 0x8, b"")
            except Exception:
                pass
        if reader is not None:
            try:
                reader.close()
            except Exception:
                pass
        if sock is not None:
            try:
                sock.close()
            except Exception:
                pass

    now_ms = int(time.time() * 1000)
    for symbol, trade_window in trade_windows.items():
        _realtime_prune_trade_window(trade_window, now_ms)
        metrics_1m = _realtime_window_metrics(trade_window, now_ms, REALTIME_OBSERVER_WINDOW_1M_SECONDS)
        metrics_3m = _realtime_window_metrics(trade_window, now_ms, REALTIME_OBSERVER_WINDOW_3M_SECONDS)
        observation = observations[symbol]
        if pd.isna(observation.get("realtime_last_price")) and trade_window:
            observation["realtime_last_price"] = float(trade_window[-1]["price"])
        observation["realtime_price_change_1m"] = metrics_1m["price_change_pct"]
        observation["realtime_price_change_3m"] = metrics_3m["price_change_pct"]
        observation["realtime_trade_count_1m"] = int(metrics_1m["trade_count"])
        observation["realtime_trade_count_3m"] = int(metrics_3m["trade_count"])
        observation["realtime_quote_volume_1m"] = float(metrics_1m["quote_volume"])
        observation["realtime_quote_volume_3m"] = float(metrics_3m["quote_volume"])

    max_trade_count = max(
        (int(item.get("realtime_trade_count_3m", 0) or 0) for item in observations.values()),
        default=0,
    )
    max_quote_volume = max(
        (float(item.get("realtime_quote_volume_3m", 0.0) or 0.0) for item in observations.values()),
        default=0.0,
    )

    for observation in observations.values():
        if observation.get("realtime_status") == "unavailable":
            continue

        trade_count_3m = int(observation.get("realtime_trade_count_3m", 0) or 0)
        quote_volume_3m = float(observation.get("realtime_quote_volume_3m", 0.0) or 0.0)
        price_change_3m = observation.get("realtime_price_change_3m")
        trade_ratio = (trade_count_3m / max_trade_count) if max_trade_count > 0 else 0.0
        volume_ratio = (quote_volume_3m / max_quote_volume) if max_quote_volume > 0 else 0.0
        price_impulse = 0.0
        if not pd.isna(price_change_3m):
            price_impulse = min(abs(float(price_change_3m)) / REALTIME_BREAKOUT_WATCH_PCT_3M, 1.0)

        activity_score = (0.45 * trade_ratio) + (0.45 * volume_ratio) + (0.10 * price_impulse)
        if activity_score >= 0.78 or (price_impulse >= 1.0 and (trade_ratio >= 0.35 or volume_ratio >= 0.35)):
            activity_label = "surge"
        elif activity_score >= 0.35:
            activity_label = "active"
        else:
            activity_label = "quiet"

        observation["realtime_activity_score"] = round(activity_score, 4)
        observation["realtime_activity_label"] = activity_label
        observation["realtime_breakout_watch"] = bool(
            (not pd.isna(price_change_3m))
            and abs(float(price_change_3m)) >= REALTIME_BREAKOUT_WATCH_PCT_3M
            and activity_label in {"active", "surge"}
        )

    return observations


def _news_clean_text(value: Any) -> str:
    text = html.unescape(str(value or ""))
    text = re.sub(r"<[^>]+>", " ", text)
    text = re.sub(r"\s+", " ", text)
    return text.strip()


def _news_contains(text: str, patterns: List[str]) -> bool:
    return any(re.search(pattern, text, flags=re.IGNORECASE) for pattern in patterns)


def news_recency_bucket(published_at: Optional[pd.Timestamp]) -> str:
    if published_at is None or pd.isna(published_at):
        return "older"
    now = pd.Timestamp.now(tz="UTC")
    age_hours = max((now - published_at).total_seconds() / 3600.0, 0.0)
    if age_hours <= 1:
        return "<=1h"
    if age_hours <= 6:
        return "<=6h"
    if age_hours <= 24:
        return "<=24h"
    return "older"


def classify_news_related_symbol(title: str, summary: str) -> str:
    text = f"{title} {summary}".lower()
    hits: List[str] = []
    if _news_contains(text, [r"\bbitcoin\b", r"\bbtc\b"]):
        hits.append("BTC")
    if _news_contains(text, [r"\bethereum\b", r"\bether\b", r"\beth\b"]):
        hits.append("ETH")
    if _news_contains(text, [r"\bsolana\b", r"\bsol\b"]):
        hits.append("SOL")
    if len(hits) == 1:
        return hits[0]
    if len(hits) >= 2:
        return "market-wide"
    if _news_contains(
        text,
        [
            r"\bcrypto\b",
            r"\bdigital asset",
            r"\bmarket\b",
            r"\bfed\b",
            r"\bcpi\b",
            r"\bfomc\b",
            r"\bsec\b",
            r"\betf\b",
        ],
    ):
        return "market-wide"
    return "unknown"


def classify_news_topic_tag(title: str, summary: str) -> str:
    text = f"{title} {summary}".lower()
    if _news_contains(text, [r"\betf\b", r"\binflow", r"\boutflow", r"\bfund\b"]):
        return "etf"
    if _news_contains(text, [r"\bfed\b", r"\bcpi\b", r"\bfomc\b", r"\binflation\b", r"\brate cut\b", r"\bmacro\b"]):
        return "macro"
    if _news_contains(text, [r"\bsec\b", r"\bcftc\b", r"\bregulat", r"\blawsuit\b", r"\bcourt\b", r"\bpolicy\b"]):
        return "regulation"
    if _news_contains(text, [r"\bbinance\b", r"\bcoinbase\b", r"\bbybit\b", r"\bkraken\b", r"\bexchange\b", r"\boutage\b"]):
        return "exchange"
    if _news_contains(text, [r"\bhack\b", r"\bexploit\b", r"\bbreach\b", r"\battack\b", r"\bstolen\b", r"\bvulnerab"]):
        return "security"
    if _news_contains(text, [r"\bupgrade\b", r"\bmainnet\b", r"\bstaking\b", r"\bvalidator\b", r"\bdefi\b", r"\becosystem\b"]):
        return "ecosystem"
    return "general"


def classify_news_impact_level(title: str, summary: str, topic_tag: str) -> str:
    text = f"{title} {summary}".lower()
    if _news_contains(
        text,
        [
            r"\bapproval\b",
            r"\breject",
            r"\bhack\b",
            r"\bexploit\b",
            r"\blawsuit\b",
            r"\bsec\b",
            r"\bcftc\b",
            r"\bfed\b",
            r"\bcpi\b",
            r"\bfomc\b",
            r"\betf\b",
            r"\boutage\b",
            r"\bbankrupt",
            r"\bliquidat",
        ],
    ):
        return "high"
    if topic_tag in {"macro", "regulation", "exchange", "etf", "security", "ecosystem"}:
        return "medium"
    return "low"


def fetch_recent_news_items() -> List[Dict[str, Any]]:
    items: List[Dict[str, Any]] = []
    now = pd.Timestamp.now(tz="UTC")
    cutoff = now - pd.Timedelta(hours=NEWS_LOOKBACK_HOURS)

    for source in NEWS_SOURCE_FEEDS:
        try:
            req = Request(source["url"], headers={"User-Agent": "Mozilla/5.0"})
            with urlopen(req, timeout=10) as response:
                payload = response.read()
        except Exception:
            continue

        try:
            root = ET.fromstring(payload)
        except Exception:
            continue

        channel = root.find("channel")
        rss_items = channel.findall("item") if channel is not None else root.findall(".//item")
        for item in rss_items[:NEWS_FETCH_LIMIT_PER_SOURCE]:
            title = _news_clean_text(item.findtext("title"))
            link = _news_clean_text(item.findtext("link"))
            summary = _news_clean_text(item.findtext("description"))
            pub_text = _news_clean_text(item.findtext("pubDate"))
            published_at: Optional[pd.Timestamp] = None
            if pub_text:
                try:
                    parsed_dt = parsedate_to_datetime(pub_text)
                    if parsed_dt.tzinfo is None:
                        parsed_dt = parsed_dt.replace(tzinfo=timezone.utc)
                    published_at = pd.Timestamp(parsed_dt).tz_convert("UTC")
                except Exception:
                    published_at = None

            if not title or published_at is None or published_at < cutoff:
                continue

            topic_tag = classify_news_topic_tag(title, summary)
            news_item = {
                "source": source["source"],
                "title": title,
                "link": link,
                "summary": summary,
                "published_at": published_at,
                "related_symbol": classify_news_related_symbol(title, summary),
                "topic_tag": topic_tag,
                "impact_level": classify_news_impact_level(title, summary, topic_tag),
                "recency_bucket": news_recency_bucket(published_at),
            }
            items.append(news_item)

    items.sort(
        key=lambda news: (
            {"high": 3, "medium": 2, "low": 1}.get(str(news.get("impact_level") or "low"), 1),
            pd.Timestamp(news.get("published_at")).timestamp() if news.get("published_at") is not None else 0.0,
        ),
        reverse=True,
    )
    return items


def summarize_news_context_for_symbols(
    symbol_specs: List[Dict[str, Any]],
    news_items: List[Dict[str, Any]],
) -> Dict[str, Dict[str, Any]]:
    context_by_symbol: Dict[str, Dict[str, Any]] = {}
    impact_rank = {"high": 3, "medium": 2, "low": 1}

    for spec in symbol_specs:
        symbol = spec["symbol"]
        symbol_code = symbol.split("/", 1)[0]
        relevant = [
            item
            for item in news_items
            if item.get("related_symbol") in {symbol_code, "market-wide"}
        ]
        relevant.sort(
            key=lambda item: (
                impact_rank.get(str(item.get("impact_level") or "low"), 1),
                pd.Timestamp(item.get("published_at")).timestamp() if item.get("published_at") is not None else 0.0,
            ),
            reverse=True,
        )
        high_impact = [item for item in relevant if str(item.get("impact_level")) == "high"]
        topic_tags = sorted({str(item.get("topic_tag") or "general") for item in relevant})
        symbol_specific_count = sum(1 for item in relevant if item.get("related_symbol") == symbol_code)
        market_wide_count = sum(1 for item in relevant if item.get("related_symbol") == "market-wide")

        if symbol_specific_count > 0 and market_wide_count > 0:
            relevance_text = "symbol-specific + market-wide"
        elif symbol_specific_count > 0:
            relevance_text = "symbol-specific"
        elif market_wide_count > 0:
            relevance_text = "market-wide only"
        else:
            relevance_text = "none"

        top_item = relevant[0] if relevant else None
        if high_impact:
            high_topics = {str(item.get("topic_tag") or "general") for item in high_impact}
            if high_topics & {"macro", "regulation", "exchange", "etf", "security"}:
                context_hint = "macro/news caution"
            elif symbol_specific_count > 0:
                context_hint = "symbol news active"
            else:
                context_hint = "news context elevated"
        elif relevant:
            context_hint = "news context elevated"
        else:
            context_hint = "none"

        news_risk_flag = "none"
        news_context_bias = "neutral"
        if high_impact:
            news_risk_flag = "caution"
            if high_topics & {"macro", "regulation", "exchange", "etf", "security"}:
                news_context_bias = "macro_risk"
            elif symbol_specific_count > 0:
                news_context_bias = "symbol_event"
            else:
                news_context_bias = "market_context"
        elif relevant:
            news_risk_flag = "elevated"
            news_context_bias = "symbol_event" if symbol_specific_count > 0 else "market_context"

        context_by_symbol[symbol] = {
            "recent_news_flag": bool(relevant),
            "recent_high_impact_news": high_impact[0]["title"] if high_impact else "none",
            "recent_news_topics": " | ".join(topic_tags) if topic_tags else "none",
            "recent_news_symbol_relevance": relevance_text,
            "news_context_hint": context_hint,
            "news_risk_flag": news_risk_flag,
            "news_context_bias": news_context_bias,
            "news_item_count_24h": len(relevant),
            "high_impact_news_count_24h": len(high_impact),
            "top_news_title": top_item["title"] if top_item else "none",
            "top_news_source": top_item["source"] if top_item else "none",
            "top_news_link": top_item["link"] if top_item else "",
        }

    return context_by_symbol


def news_context_summary_label(context: Dict[str, Any]) -> str:
    risk_flag = str(context.get("news_risk_flag") or "none")
    bias = str(context.get("news_context_bias") or "neutral")
    if risk_flag == "caution" and bias == "macro_risk":
        return "macro/news caution"
    if risk_flag == "caution" and bias == "symbol_event":
        return "symbol event caution"
    if risk_flag == "caution":
        return "market news caution"
    if risk_flag == "elevated" and bias == "symbol_event":
        return "symbol news active"
    if risk_flag == "elevated":
        return "news context elevated"
    return "neutral news context"


def cleanup_news_debug_output() -> None:
    for path in [NEWS_DEBUG_LOG, "news_context.csv"]:
        if not path:
            continue
        if not os.path.exists(path):
            continue
        try:
            os.remove(path)
        except OSError:
            pass


def write_debug_news_context_log(
    observation_time: str,
    symbol_specs: List[Dict[str, Any]],
    news_context_by_symbol: Dict[str, Dict[str, Any]],
) -> None:
    ensure_csv_schema(NEWS_DEBUG_LOG, NEWS_DEBUG_COLUMNS)
    for spec in symbol_specs:
        symbol = spec["symbol"]
        context = dict(news_context_by_symbol.get(symbol, {}))
        record = {
            "observation_time": observation_time,
            "symbol": symbol,
            "recent_news_flag": bool(context.get("recent_news_flag", False)),
            "recent_high_impact_news": context.get("recent_high_impact_news", "none"),
            "recent_news_topics": context.get("recent_news_topics", "none"),
            "recent_news_symbol_relevance": context.get("recent_news_symbol_relevance", "none"),
            "news_context_hint": context.get("news_context_hint", "none"),
            "news_item_count_24h": int(context.get("news_item_count_24h", 0) or 0),
            "high_impact_news_count_24h": int(context.get("high_impact_news_count_24h", 0) or 0),
            "top_news_title": context.get("top_news_title", "none"),
            "top_news_source": context.get("top_news_source", "none"),
            "top_news_link": context.get("top_news_link", ""),
        }
        upsert_row(NEWS_DEBUG_LOG, record, key_col=["symbol", "observation_time"])


def strategy_context_from_row(row: pd.Series) -> Dict[str, Any]:
    market = str(row.get("state", "mixed"))
    profile = strategy_profile_for_state(market)
    return {
        "market_state": market,
        "strategy_type": profile["strategy_type"],
        "allow_trades": bool(profile["allow_trades"]),
        "score_threshold": profile.get("score_threshold"),
        "strict_filters": bool(profile.get("strict_filters", False)),
        "sar_alignment_required": bool(profile.get("sar_alignment_required", False)),
        "description": profile.get("description", ""),
    }


def json_text(value: Any) -> str:
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def side_is_long(side: str) -> bool:
    return str(side).upper() == "LONG"


def side_price_move(side: str, entry_price: float, current_price: float) -> float:
    if side_is_long(side):
        return current_price - entry_price
    return entry_price - current_price


def leg_pnl_components(side: str, entry_price: float, exit_price: float, qty: float) -> Tuple[float, float, float]:
    if side_is_long(side):
        gross_pnl = (exit_price - entry_price) * qty
    else:
        gross_pnl = (entry_price - exit_price) * qty

    turnover = (entry_price + exit_price) * qty
    cost = turnover * (risk_config()["fee_rate"] + risk_config()["slippage_rate"])
    return gross_pnl, cost, gross_pnl - cost


def favorable_price_on_bar(side: str, row: pd.Series) -> float:
    return float(row["high"]) if side_is_long(side) else float(row["low"])


def adverse_price_on_bar(side: str, row: pd.Series) -> float:
    return float(row["low"]) if side_is_long(side) else float(row["high"])


def next_daily_reset_ts(now_ts: pd.Timestamp) -> pd.Timestamp:
    normalized = pd.Timestamp(now_ts)
    if normalized.tzinfo is None:
        normalized = normalized.tz_localize("UTC")
    else:
        normalized = normalized.tz_convert("UTC")
    return normalized.normalize() + pd.Timedelta(days=1)


def ensure_daily_risk_bucket(state: Dict[str, Any], now_ts: pd.Timestamp) -> None:
    now_ts = pd.Timestamp(now_ts)
    if now_ts.tzinfo is None:
        now_ts = now_ts.tz_localize("UTC")
    else:
        now_ts = now_ts.tz_convert("UTC")

    current_day = now_ts.strftime("%Y-%m-%d")
    if state.get("daily_pnl_date") != current_day:
        state["daily_pnl_date"] = current_day
        state["daily_realized_pnl"] = 0.0
        state["daily_loss_limit_hit"] = False


def set_pause(state: Dict[str, Any], until_ts: pd.Timestamp, reason: str) -> None:
    existing = parse_utc_timestamp(state.get("paused_until"))
    if existing is None or until_ts > existing:
        state["paused_until"] = to_iso(until_ts)
    state["pause_reason"] = reason
    state["strategy_pause_reason"] = reason


def evaluate_pause_rules(state: Dict[str, Any], now_ts: pd.Timestamp) -> None:
    ensure_daily_risk_bucket(state, now_ts)
    risk = risk_config()

    state["recent_loss_streak_hit"] = int(state.get("consecutive_losses", 0)) >= int(risk["max_consecutive_losses"])
    state["daily_loss_limit_hit"] = float(state.get("daily_realized_pnl", 0.0)) <= -START_BALANCE * float(risk["daily_loss_limit_pct"])

    peak_balance = float(state.get("peak_balance", START_BALANCE) or 0.0)
    balance = float(state.get("balance", START_BALANCE) or 0.0)
    drawdown_pct_fraction = 0.0
    if peak_balance > 0:
        drawdown_pct_fraction = max(0.0, (peak_balance - balance) / peak_balance)

    if state["daily_loss_limit_hit"]:
        set_pause(state, next_daily_reset_ts(now_ts), "daily_loss_limit")
    elif state["recent_loss_streak_hit"]:
        set_pause(
            state,
            pd.Timestamp(now_ts).tz_convert("UTC") + pd.Timedelta(hours=int(risk["loss_streak_pause_hours"])),
            f"loss_streak_{state['consecutive_losses']}",
        )
    elif drawdown_pct_fraction >= float(risk["max_drawdown_pct"]):
        set_pause(
            state,
            pd.Timestamp(now_ts).tz_convert("UTC") + pd.Timedelta(hours=int(risk["drawdown_pause_hours"])),
            f"drawdown_{drawdown_pct_fraction:.2%}",
        )
    elif not parse_utc_timestamp(state.get("paused_until")):
        state["strategy_pause_reason"] = None


def default_management_flags() -> Dict[str, Any]:
    return {
        "breakeven_triggered": False,
        "partial_take_profit_triggered": False,
        "trailing_triggered": False,
        "sar_protection_active": False,
    }


def append_management_event(
    state: Dict[str, Any],
    pos: Dict[str, Any],
    row: pd.Series,
    message: str,
    management_events: Optional[List[str]] = None,
) -> None:
    timestamp = to_iso(pd.Timestamp(row["time"]))
    event_text = f"{timestamp} | {message}"
    pos.setdefault("management_event_log", []).append(event_text)
    if len(pos["management_event_log"]) > 50:
        pos["management_event_log"] = pos["management_event_log"][-50:]
    state["last_management_event"] = event_text
    state["last_management_event_time"] = timestamp
    if management_events is not None:
        management_events.append(message)


def update_position_stop(
    state: Dict[str, Any],
    pos: Dict[str, Any],
    row: pd.Series,
    new_stop_price: float,
    reason: str,
    management_events: Optional[List[str]] = None,
) -> bool:
    current_stop = float(pos.get("current_stop_price", pos.get("stop_price", np.nan)))
    if pd.isna(current_stop):
        current_stop = float(pos["initial_stop_price"])

    improved = new_stop_price > current_stop if side_is_long(pos["side"]) else new_stop_price < current_stop
    if not improved:
        return False

    pos["current_stop_price"] = float(new_stop_price)
    pos["stop_price"] = float(new_stop_price)
    pos["current_stop_updates_count"] = int(pos.get("current_stop_updates_count", 0)) + 1
    append_management_event(
        state,
        pos,
        row,
        f"{reason}: current_stop_price -> {fmt_num(float(new_stop_price))}",
        management_events=management_events,
    )
    return True


def normalize_open_position(pos: Dict[str, Any]) -> Dict[str, Any]:
    spec = active_symbol_spec()
    management = position_management_config()
    normalized = dict(pos)
    entry_price = float(normalized.get("entry_price", 0.0) or 0.0)
    qty = float(normalized.get("qty", 0.0) or 0.0)
    initial_stop = float(
        normalized.get(
            "initial_stop_price",
            normalized.get("current_stop_price", normalized.get("stop_price", entry_price)),
        )
    )
    current_stop = float(normalized.get("current_stop_price", normalized.get("stop_price", initial_stop)))
    tp2 = float(normalized.get("take_profit_2", normalized.get("take_price", entry_price)))
    risk_r = abs(entry_price - initial_stop)

    normalized.setdefault("symbol", spec["symbol"])
    normalized.setdefault("timeframe", spec["timeframe"])
    normalized.setdefault("strategy_type", strategy_profile_for_state(normalized.get("market_state", "mixed"))["strategy_type"])
    normalized["initial_stop_price"] = initial_stop
    normalized["current_stop_price"] = current_stop
    normalized["stop_price"] = current_stop
    normalized["take_profit_1"] = float(normalized.get("take_profit_1", tp2))
    normalized["take_profit_2"] = tp2
    normalized["take_price"] = tp2
    normalized["risk_R"] = float(normalized.get("risk_R", risk_r))
    normalized.setdefault("atr_at_entry", normalized.get("atr"))
    normalized.setdefault("atr_pct_at_entry", normalized.get("atr_pct"))
    normalized.setdefault("atr_regime_label", classify_atr_regime_label(normalized.get("atr_pct_at_entry")))
    normalized.setdefault("bar_range_atr_at_entry", normalized.get("bar_range_atr"))
    normalized.setdefault("two_bar_range_atr_at_entry", normalized.get("two_bar_range_atr"))
    normalized.setdefault(
        "atr_risk_budget_multiplier",
        atr_risk_budget_multiplier_for_regime(str(normalized.get("atr_regime_label", "unknown"))),
    )
    normalized.setdefault("adx_at_entry", normalized.get("adx"))
    normalized.setdefault("rsi_at_entry", normalized.get("rsi"))
    normalized.setdefault("ema20_at_entry", normalized.get("ema20"))
    normalized.setdefault("ema50_at_entry", normalized.get("ema50"))
    normalized.setdefault("ema200_at_entry", normalized.get("ema200"))
    normalized.setdefault("sar_at_entry", normalized.get("sar"))
    normalized.setdefault("market_state_at_entry", normalized.get("market_state"))
    normalized.setdefault("signal_breakdown", {})
    normalized.setdefault("entry_reasons", normalized.get("reasons", []))
    normalized.setdefault("reject_reason", "")
    normalized.setdefault("reject_reasons", [])
    normalized.setdefault("breakout_quality_score", 0)
    normalized.setdefault("continuation_quality_score", 0)
    normalized.setdefault("entry_quality_label", "unknown")
    normalized.setdefault("management_flags", default_management_flags())
    normalized.setdefault("management_event_log", [])
    normalized.setdefault("remaining_qty", qty)
    normalized.setdefault("tp1_qty", qty * float(management["tp1_qty_fraction"]))
    normalized.setdefault("tp2_qty", max(0.0, qty - float(normalized["tp1_qty"])))
    normalized.setdefault("realized_gross_pnl", 0.0)
    normalized.setdefault("realized_costs", 0.0)
    normalized.setdefault("realized_net_pnl", 0.0)
    normalized.setdefault("current_stop_updates_count", 0)
    normalized.setdefault("tp_stage_reached", 0)
    normalized["management_flags"] = {
        **default_management_flags(),
        **dict(normalized.get("management_flags", {})),
    }
    return normalized

# ------------------------
# Indicators
# ------------------------


def ema(series: pd.Series, length: int) -> pd.Series:
    return series.ewm(span=length, adjust=False).mean()


def rsi(series: pd.Series, length: int) -> pd.Series:
    delta = series.diff()
    gain = delta.clip(lower=0)
    loss = -delta.clip(upper=0)
    avg_gain = gain.rolling(length).mean()
    avg_loss = loss.rolling(length).mean()
    rs = avg_gain / avg_loss.replace(0, np.nan)
    return 100 - (100 / (1 + rs))


def atr(df: pd.DataFrame, length: int) -> pd.Series:
    hl = df["high"] - df["low"]
    hc = (df["high"] - df["close"].shift()).abs()
    lc = (df["low"] - df["close"].shift()).abs()
    tr = pd.concat([hl, hc, lc], axis=1).max(axis=1)
    return tr.rolling(length).mean()


def adx(df: pd.DataFrame, length: int) -> pd.Series:
    up = df["high"].diff()
    down = -df["low"].diff()
    up = up.clip(lower=0)
    down = down.clip(lower=0)
    tr = atr(df, length).replace(0, np.nan)
    plus = 100 * (up.rolling(length).mean() / tr)
    minus = 100 * (down.rolling(length).mean() / tr)
    dx = (plus - minus).abs() / (plus + minus).replace(0, np.nan) * 100
    return dx.rolling(length).mean()


def parabolic_sar(
    df: pd.DataFrame,
    acceleration: float = 0.02,
    max_acceleration: float = 0.2,
) -> pd.Series:
    if df.empty:
        return pd.Series(dtype=float)

    highs = df["high"].astype(float).to_numpy()
    lows = df["low"].astype(float).to_numpy()
    closes = df["close"].astype(float).to_numpy()
    sar = np.full(len(df), np.nan, dtype=float)
    bull = True

    if len(df) >= 2 and closes[1] < closes[0]:
        bull = False

    ep = highs[0] if bull else lows[0]
    sar[0] = lows[0] if bull else highs[0]
    af = acceleration

    for i in range(1, len(df)):
        prior_sar = sar[i - 1]
        current_sar = prior_sar + af * (ep - prior_sar)

        if bull:
            current_sar = min(current_sar, lows[i - 1])
            if i > 1:
                current_sar = min(current_sar, lows[i - 2])

            if lows[i] < current_sar:
                bull = False
                current_sar = ep
                ep = lows[i]
                af = acceleration
            else:
                if highs[i] > ep:
                    ep = highs[i]
                    af = min(af + acceleration, max_acceleration)
        else:
            current_sar = max(current_sar, highs[i - 1])
            if i > 1:
                current_sar = max(current_sar, highs[i - 2])

            if highs[i] > current_sar:
                bull = True
                current_sar = ep
                ep = highs[i]
                af = acceleration
            else:
                if lows[i] < ep:
                    ep = lows[i]
                    af = min(af + acceleration, max_acceleration)

        sar[i] = current_sar

    return pd.Series(sar, index=df.index)

# ------------------------
# Data
# ------------------------


def fetch() -> pd.DataFrame:
    spec = active_symbol_spec()
    ex = ccxt.binanceusdm({"enableRateLimit": True})
    data = ex.fetch_ohlcv(spec["symbol"], spec["timeframe"], limit=LIMIT)
    df = pd.DataFrame(data, columns=["time", "open", "high", "low", "close", "volume"])
    df["time"] = pd.to_datetime(df["time"], unit="ms", utc=True)
    return df


def build(df: pd.DataFrame) -> pd.DataFrame:
    indicators = indicator_config()
    df = df.copy()
    df["ema20"] = ema(df["close"], indicators["ema_fast"])
    df["ema50"] = ema(df["close"], indicators["ema_slow"])
    df["ema200"] = ema(df["close"], indicators["ema_macro"])
    df["rsi"] = rsi(df["close"], indicators["rsi_len"])
    df["atr"] = atr(df, indicators["atr_len"])
    df["adx"] = adx(df, indicators["adx_len"])
    df["sar"] = parabolic_sar(
        df,
        acceleration=float(indicators["sar_acceleration"]),
        max_acceleration=float(indicators["sar_max_acceleration"]),
    )
    df["sar_trend"] = np.where(df["close"] >= df["sar"], "bullish", "bearish")
    df["atr_pct"] = df["atr"] / df["close"]
    df["bar_range"] = df["high"] - df["low"]
    df["bar_range_atr"] = df["bar_range"] / df["atr"].replace(0, np.nan)
    df["prev_bar_range_atr"] = df["bar_range_atr"].shift(1)
    df["two_bar_range_atr"] = (df["bar_range"] + df["bar_range"].shift(1)) / df["atr"].replace(0, np.nan)
    df["state"] = df.apply(market_state, axis=1)
    df["state_reason"] = df.apply(market_state_reason, axis=1)
    df["strategy_type"] = df.apply(lambda row: strategy_context_from_row(row)["strategy_type"], axis=1)
    return df

# ------------------------
# Market State
# ------------------------


def market_state(row: pd.Series) -> str:
    state_cfg = market_state_config()
    adx_value = row.get("adx", np.nan)
    if pd.isna(adx_value):
        return "mixed"
    if adx_value > state_cfg["trend_adx_min"]:
        return "trend"
    if adx_value < state_cfg["range_adx_max"]:
        return "range"
    return "mixed"


def market_state_reason(row: pd.Series) -> str:
    state_cfg = market_state_config()
    adx_value = row.get("adx", np.nan)
    if pd.isna(adx_value):
        return "adx_unavailable_default_mixed"
    if adx_value > state_cfg["trend_adx_min"]:
        return "adx_above_trend_min"
    if adx_value < state_cfg["range_adx_max"]:
        return "adx_below_range_max"
    return "adx_between_range_and_trend"


def threshold_used_for_state(market: str) -> Optional[int]:
    profile = strategy_profile_for_state(market)
    threshold = profile.get("score_threshold")
    return int(threshold) if threshold is not None else None

# ------------------------
# Signal logic
# ------------------------


def empty_signal_breakdown() -> Dict[str, int]:
    return {key: 0 for key in SIGNAL_BREAKDOWN_COMPONENTS}


def format_breakdown_text(breakdown: Dict[str, Any]) -> str:
    return ", ".join(f"{key}={int(breakdown.get(key, 0))}" for key in SIGNAL_BREAKDOWN_COMPONENTS)


def safe_numeric(value: Any) -> float:
    try:
        return float(value)
    except Exception:
        return float("nan")


def classify_atr_regime_label(atr_pct: Any) -> str:
    atr_pct_value = safe_numeric(atr_pct)
    if pd.isna(atr_pct_value):
        return "unknown"

    risk = risk_config()
    if atr_pct_value < float(risk["atr_regime_low_pct"]):
        return "low"
    if atr_pct_value > float(risk["atr_regime_high_pct"]):
        return "high"
    return "normal"


def signal_score_bucket_label(score: Any, extended: bool = False) -> str:
    score_value = safe_numeric(score)
    if pd.isna(score_value):
        return "unknown"
    if score_value < 70:
        return "<70"
    if score_value < 80:
        return "70-79"
    if not extended:
        return "80+"
    if score_value < 90:
        return "80-89"
    return "90+"


def atr_risk_budget_multiplier_for_regime(atr_regime_label: str) -> float:
    if not bool(risk_config().get("enable_atr_risk_budget", False)):
        return 1.0
    regime = str(atr_regime_label)
    if regime == "low":
        return float(risk_config().get("low_atr_risk_budget_multiplier", 1.0))
    if regime == "high":
        return float(risk_config().get("high_atr_risk_budget_multiplier", 1.0))
    return float(risk_config().get("normal_atr_risk_budget_multiplier", 1.0))


def atr_participation_posture_for_regime(atr_regime_label: str) -> str:
    regime = str(atr_regime_label)
    if regime == "high":
        return "very_cautious"
    if regime == "low":
        return "cautious"
    if regime == "normal":
        return "active"
    return "cautious"


def atr_management_posture_for_regime(atr_regime_label: str) -> str:
    regime = str(atr_regime_label)
    if regime == "high":
        return "defensive"
    if regime == "low":
        return "conservative"
    if regime == "normal":
        return "normal"
    return "conservative"


def trade_plan_position_posture(signal: Dict[str, Any], gate: Dict[str, Any]) -> str:
    direction = str(signal.get("direction") or "")
    if direction not in {"LONG", "SHORT"}:
        return "no_setup"
    if bool(gate.get("allow", False)):
        return "tradable_ready"
    reasons = [str(reason) for reason in gate.get("reasons", [])]
    if any(reason.startswith("symbol_policy_") for reason in reasons):
        return "policy_blocked_watch"
    return "blocked_setup"


def trade_plan_caution_flags(signal: Dict[str, Any], gate: Dict[str, Any]) -> List[str]:
    flags: List[str] = []
    for item in signal.get("selected_quality_warnings", []) or []:
        text = str(item).strip()
        if text and text not in flags:
            flags.append(text)
    if not bool(gate.get("allow", False)):
        blocked_reason = str(gate.get("primary_block_reason") or gate.get("reject_reason") or "").strip()
        if blocked_reason:
            flags.append(f"blocked:{blocked_reason}")
    return flags


def normalized_margin_mode(value: Any) -> str:
    return "cross" if str(value or "").strip().lower() == "cross" else "isolated"


def execution_plan_for_spec(spec: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    target_spec = spec if spec is not None else active_symbol_spec()
    cfg = dict(execution_plan_config() or {})
    symbol = str(target_spec.get("symbol", ""))
    max_leverage_map = dict(cfg.get("max_leverage_by_symbol", {}) or {})
    account_capital = max(float(cfg.get("account_capital", START_BALANCE) or START_BALANCE), 1.0)
    account_equity = max(float(cfg.get("account_equity", account_capital) or account_capital), 1.0)
    default_leverage = max(float(cfg.get("default_leverage", 1.0) or 1.0), 1.0)
    max_leverage = max(float(max_leverage_map.get(symbol, default_leverage) or default_leverage), 1.0)
    leverage = min(default_leverage, max_leverage)
    max_margin_usage_pct = min(max(float(cfg.get("max_margin_usage_pct", 0.18) or 0.18), 0.01), 1.0)
    max_notional_per_trade = max(
        float(cfg.get("max_notional_per_trade", account_capital * 0.35) or (account_capital * 0.35)),
        1.0,
    )
    return {
        "account_capital": account_capital,
        "account_equity": account_equity,
        "margin_mode": normalized_margin_mode(cfg.get("margin_mode", "isolated")),
        "default_leverage": default_leverage,
        "max_leverage": max_leverage,
        "leverage": leverage,
        "max_margin_usage_pct": max_margin_usage_pct,
        "max_notional_per_trade": max_notional_per_trade,
        "allow_add_position": bool(cfg.get("allow_add_position", False)),
        "allow_reduce_position": bool(cfg.get("allow_reduce_position", True)),
        "allow_partial_take_profit": bool(cfg.get("allow_partial_take_profit", True)),
        "planning_fee_rate": float(cfg.get("planning_fee_rate", risk_config().get("fee_rate", FEE_RATE)) or risk_config().get("fee_rate", FEE_RATE)),
        "planning_slippage_rate": float(
            cfg.get("planning_slippage_rate", risk_config().get("slippage_rate", SLIPPAGE_RATE))
            or risk_config().get("slippage_rate", SLIPPAGE_RATE)
        ),
    }


def effective_execution_policy_posture(
    spec: Optional[Dict[str, Any]] = None,
    graduation_status: Optional[Dict[str, Any]] = None,
) -> str:
    target_spec = spec if spec is not None else active_symbol_spec()
    graduation_status = dict(graduation_status or {})
    posture = effective_policy_posture_for_spec(target_spec, graduation_status=graduation_status)
    if posture == "pre_graduation_conservative":
        posture = effective_policy_posture_for_spec(target_spec, graduation_status={})
    return posture


def execution_posture_label(
    spec: Optional[Dict[str, Any]] = None,
    graduation_status: Optional[Dict[str, Any]] = None,
    margin_mode: Optional[str] = None,
) -> str:
    target_spec = spec if spec is not None else active_symbol_spec()
    posture = effective_execution_policy_posture(target_spec, graduation_status=graduation_status)
    if posture in {
        "observer_only_until_coin_graduates",
        "long_only_until_short_side_graduates",
        "short_only_until_long_side_graduates",
        "disabled_until_manual_review",
    }:
        return posture
    if normalized_margin_mode(margin_mode or execution_plan_for_spec(target_spec).get("margin_mode")) == "cross":
        return "cross_not_recommended"
    return "isolated_reduced_risk"


def execution_scale_policy_text(execution_cfg: Dict[str, Any]) -> str:
    return (
        f"add_position={'allowed' if bool(execution_cfg.get('allow_add_position', False)) else 'not_allowed'}|"
        f"reduce_position={'allowed' if bool(execution_cfg.get('allow_reduce_position', True)) else 'not_allowed'}|"
        f"partial_tp={'enabled' if bool(execution_cfg.get('allow_partial_take_profit', True)) else 'disabled'}"
    )


def build_execution_plan_overlay(
    state: Dict[str, Any],
    spec: Dict[str, Any],
    entry_price: float,
    stop_price: float,
    tp1_price: float,
    tp2_price: float,
    risk_budget_multiplier: float,
    graduation_status: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    execution_cfg = execution_plan_for_spec(spec)
    account_capital = float(execution_cfg["account_capital"])
    account_equity = float(execution_cfg["account_equity"])
    leverage = max(float(execution_cfg["leverage"]), 1.0)
    max_margin_usage_pct = float(execution_cfg["max_margin_usage_pct"])
    max_notional_per_trade = float(execution_cfg["max_notional_per_trade"])
    fee_rate = float(execution_cfg["planning_fee_rate"])
    slippage_rate = float(execution_cfg["planning_slippage_rate"])
    base_risk_pct = float(risk_config().get("risk_per_trade", RISK_PER_TRADE))
    stop_distance = abs(float(entry_price) - float(stop_price))
    risk_amount_quote = max(account_equity * base_risk_pct * float(risk_budget_multiplier), 1.0)
    raw_qty = calc_qty(account_equity, entry_price, stop_price, risk_budget_multiplier=risk_budget_multiplier)
    raw_notional = max(float(raw_qty) * float(entry_price), 0.0)
    max_margin_quote = account_equity * max_margin_usage_pct
    margin_notional_cap = max_margin_quote * leverage
    allowed_notional = min(raw_notional, margin_notional_cap, max_notional_per_trade)
    final_qty = max(float(allowed_notional / entry_price), 0.0) if entry_price > 0 else 0.0
    notional_value = max(final_qty * float(entry_price), 0.0)
    estimated_margin_required = notional_value / leverage if leverage > 0 else notional_value
    margin_usage_pct = estimated_margin_required / account_equity if account_equity > 0 else np.nan
    effective_risk_amount_quote = final_qty * stop_distance
    estimated_entry_cost = notional_value * (fee_rate + slippage_rate)
    estimated_exit_cost = max(final_qty * float(stop_price), 0.0) * (fee_rate + slippage_rate)
    estimated_total_cost = estimated_entry_cost + estimated_exit_cost
    max_loss_with_cost_quote = effective_risk_amount_quote + estimated_total_cost
    cap_flags: List[str] = []
    if raw_notional - allowed_notional > 1e-9:
        if allowed_notional <= margin_notional_cap + 1e-9:
            cap_flags.append("margin_usage_cap_applied")
        if allowed_notional <= max_notional_per_trade + 1e-9:
            cap_flags.append("max_notional_cap_applied")
    if normalized_margin_mode(execution_cfg.get("margin_mode")) == "cross":
        cap_flags.append("cross_margin_not_recommended_for_default_plan")

    management = position_management_config()
    tp1_qty = final_qty * float(management.get("tp1_qty_fraction", 0.5))
    tp2_qty = max(0.0, final_qty - tp1_qty)
    return {
        "planned_account_capital": account_capital,
        "planned_account_equity": account_equity,
        "planned_risk_per_trade_pct": base_risk_pct * 100.0,
        "planned_risk_amount_quote": effective_risk_amount_quote,
        "planned_raw_risk_budget_quote": risk_amount_quote,
        "planned_margin_mode": normalized_margin_mode(execution_cfg.get("margin_mode")),
        "planned_leverage": leverage,
        "planned_suggested_entry_price": float(entry_price),
        "planned_stop_loss_price": float(stop_price),
        "planned_take_profit_1": float(tp1_price),
        "planned_take_profit_2": float(tp2_price),
        "planned_qty": final_qty,
        "planned_tp1_qty": tp1_qty,
        "planned_tp2_qty": tp2_qty,
        "planned_notional_value": notional_value,
        "planned_estimated_margin_required": estimated_margin_required,
        "planned_margin_usage_pct": margin_usage_pct * 100.0 if not pd.isna(margin_usage_pct) else np.nan,
        "planned_max_margin_usage_pct": max_margin_usage_pct * 100.0,
        "planned_max_notional_per_trade": max_notional_per_trade,
        "planned_fee_rate": fee_rate,
        "planned_slippage_rate": slippage_rate,
        "planned_estimated_entry_cost": estimated_entry_cost,
        "planned_estimated_exit_cost": estimated_exit_cost,
        "planned_estimated_total_cost": estimated_total_cost,
        "planned_max_loss_with_cost_quote": max_loss_with_cost_quote,
        "planned_execution_posture": execution_posture_label(
            spec,
            graduation_status=graduation_status,
            margin_mode=execution_cfg.get("margin_mode"),
        ),
        "planned_add_position_allowed": bool(execution_cfg.get("allow_add_position", False)),
        "planned_reduce_position_allowed": bool(execution_cfg.get("allow_reduce_position", True)),
        "planned_partial_tp_enabled": bool(execution_cfg.get("allow_partial_take_profit", True)),
        "planned_scale_policy": execution_scale_policy_text(execution_cfg),
        "planned_execution_cap_flags": normalize_reason_list(cap_flags),
    }


def format_trade_plan_execution_lines(preview: Dict[str, Any], prefix: str = "  ") -> List[str]:
    preview = dict(preview or {})
    if not preview:
        return [f"{prefix}execution_plan: none"]
    return [
        (
            f"{prefix}execution_plan: capital={fmt_num(preview.get('planned_account_capital'))} "
            f"equity={fmt_num(preview.get('planned_account_equity'))} "
            f"margin_mode={preview.get('planned_margin_mode') or 'isolated'} "
            f"leverage={fmt_num(preview.get('planned_leverage'))}x "
            f"posture={preview.get('planned_execution_posture') or 'isolated_reduced_risk'}"
        ),
        (
            f"{prefix}execution_risk: risk_per_trade={fmt_num(preview.get('planned_risk_per_trade_pct'))}% "
            f"risk_amount={fmt_num(preview.get('planned_risk_amount_quote'))} "
            f"max_loss_with_cost={fmt_num(preview.get('planned_max_loss_with_cost_quote'))}"
        ),
        (
            f"{prefix}execution_size: qty={fmt_num(preview.get('planned_qty'), 4)} "
            f"notional={fmt_num(preview.get('planned_notional_value'))} "
            f"margin_required={fmt_num(preview.get('planned_estimated_margin_required'))} "
            f"margin_usage={fmt_num(preview.get('planned_margin_usage_pct'))}% "
            f"(cap={fmt_num(preview.get('planned_max_margin_usage_pct'))}%)"
        ),
        (
            f"{prefix}execution_targets: entry={fmt_num(preview.get('planned_suggested_entry_price'))} "
            f"stop={fmt_num(preview.get('planned_stop_loss_price'))} "
            f"tp1={fmt_num(preview.get('planned_take_profit_1'))} "
            f"tp2={fmt_num(preview.get('planned_take_profit_2'))}"
        ),
        (
            f"{prefix}execution_costs: fee_rate={fmt_num(float(preview.get('planned_fee_rate', 0.0) or 0.0) * 100.0)}% "
            f"slippage_rate={fmt_num(float(preview.get('planned_slippage_rate', 0.0) or 0.0) * 100.0)}% "
            f"entry_cost={fmt_num(preview.get('planned_estimated_entry_cost'))} "
            f"exit_cost={fmt_num(preview.get('planned_estimated_exit_cost'))} "
            f"total_cost={fmt_num(preview.get('planned_estimated_total_cost'))}"
        ),
        (
            f"{prefix}scale_policy: {preview.get('planned_scale_policy') or 'add_position=not_allowed|reduce_position=allowed|partial_tp=enabled'} "
            f"(tp1_qty={fmt_num(preview.get('planned_tp1_qty'), 4)}, tp2_qty={fmt_num(preview.get('planned_tp2_qty'), 4)})"
        ),
        (
            f"{prefix}execution_caps: {' | '.join(preview.get('planned_execution_cap_flags', [])) or 'none'}"
        ),
    ]


def build_trade_plan_preview(
    state: Dict[str, Any],
    row: pd.Series,
    signal: Dict[str, Any],
    gate: Dict[str, Any],
    symbol_spec: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    spec = symbol_spec or active_symbol_spec()
    direction = str(signal.get("direction") or "")
    price = safe_numeric(row.get("close"))
    atr_value = safe_numeric(row.get("atr"))
    atr_pct_value = safe_numeric(row.get("atr_pct"))
    atr_regime_label = classify_atr_regime_label(atr_pct_value)
    risk_budget_multiplier = atr_risk_budget_multiplier_for_regime(atr_regime_label)
    atr_participation_posture = atr_participation_posture_for_regime(atr_regime_label)
    atr_management_posture = atr_management_posture_for_regime(atr_regime_label)
    policy_context = gate.get("symbol_policy_summary") or symbol_policy_summary_text(spec)
    posture = trade_plan_position_posture(signal, gate)
    caution_flags = trade_plan_caution_flags(signal, gate)
    execution_cfg = execution_plan_for_spec(spec)
    if atr_participation_posture != "active":
        caution_flags.append(f"atr:{atr_participation_posture}")
    if atr_management_posture != "normal":
        caution_flags.append(f"atr_mgmt:{atr_management_posture}")
    if normalized_margin_mode(execution_cfg.get("margin_mode")) == "cross":
        caution_flags.append("cross_margin_not_recommended_for_default_plan")

    preview: Dict[str, Any] = {
        "symbol": str(spec.get("symbol")),
        "timeframe": str(spec.get("timeframe")),
        "direction": direction if direction in {"LONG", "SHORT"} else "NONE",
        "planned_tradeable_flag": bool(gate.get("allow", False)),
        "planned_position_posture": posture,
        "planned_policy_context": policy_context,
        "planned_atr_regime": atr_regime_label,
        "planned_risk_budget_multiplier": float(risk_budget_multiplier),
        "planned_atr_participation_posture": atr_participation_posture,
        "planned_atr_management_posture": atr_management_posture,
        "planned_caution_flags": caution_flags,
        "planned_entry_price": None,
        "planned_stop_price": None,
        "planned_tp1_price": None,
        "planned_tp2_price": None,
        "planned_stop_distance_atr": None,
        "planned_tp1_distance_atr": None,
        "planned_tp2_distance_atr": None,
        "planned_current_pool": MARKET_SCAN_POOL,
        "planned_pool_enter_reason": "base_trade_plan_preview_only",
        "planned_lifecycle_stage": None,
        "planned_profile_status": None,
        "planned_factor_health_status": None,
        "planned_graduation_stage": None,
        "planned_scheduler_rank": None,
        "planned_scheduler_score": None,
        "planned_scheduler_selected": False,
        "planned_allow_active_position_pool": False,
        "planned_competition_note": "scheduler_not_applied_yet",
        "planned_primary_risks": [],
        "planned_trade_plan_summary": posture,
        "planned_account_capital": float(execution_cfg.get("account_capital", START_BALANCE)),
        "planned_account_equity": float(execution_cfg.get("account_equity", START_BALANCE)),
        "planned_risk_per_trade_pct": float(risk_config().get("risk_per_trade", RISK_PER_TRADE)) * 100.0,
        "planned_risk_amount_quote": None,
        "planned_raw_risk_budget_quote": None,
        "planned_margin_mode": normalized_margin_mode(execution_cfg.get("margin_mode")),
        "planned_leverage": float(execution_cfg.get("leverage", 1.0)),
        "planned_suggested_entry_price": None,
        "planned_stop_loss_price": None,
        "planned_take_profit_1": None,
        "planned_take_profit_2": None,
        "planned_qty": None,
        "planned_tp1_qty": None,
        "planned_tp2_qty": None,
        "planned_notional_value": None,
        "planned_estimated_margin_required": None,
        "planned_margin_usage_pct": None,
        "planned_max_margin_usage_pct": float(execution_cfg.get("max_margin_usage_pct", 0.18)) * 100.0,
        "planned_max_notional_per_trade": float(execution_cfg.get("max_notional_per_trade", START_BALANCE * 0.35)),
        "planned_fee_rate": float(execution_cfg.get("planning_fee_rate", risk_config().get("fee_rate", FEE_RATE))),
        "planned_slippage_rate": float(execution_cfg.get("planning_slippage_rate", risk_config().get("slippage_rate", SLIPPAGE_RATE))),
        "planned_estimated_entry_cost": None,
        "planned_estimated_exit_cost": None,
        "planned_estimated_total_cost": None,
        "planned_max_loss_with_cost_quote": None,
        "planned_execution_posture": execution_posture_label(spec, margin_mode=execution_cfg.get("margin_mode")),
        "planned_add_position_allowed": bool(execution_cfg.get("allow_add_position", False)),
        "planned_reduce_position_allowed": bool(execution_cfg.get("allow_reduce_position", True)),
        "planned_partial_tp_enabled": bool(execution_cfg.get("allow_partial_take_profit", True)),
        "planned_scale_policy": execution_scale_policy_text(execution_cfg),
        "planned_execution_cap_flags": [],
    }

    if direction not in {"LONG", "SHORT"} or pd.isna(price) or pd.isna(atr_value) or atr_value <= 0:
        return preview

    management = position_management_config()
    if direction == "LONG":
        stop_price = price - float(risk_config()["stop_atr_mult"]) * atr_value
        tp1_price = price + float(management["tp1_atr_mult"]) * atr_value
        tp2_price = price + float(management["tp2_atr_mult"]) * atr_value
    else:
        stop_price = price + float(risk_config()["stop_atr_mult"]) * atr_value
        tp1_price = price - float(management["tp1_atr_mult"]) * atr_value
        tp2_price = price - float(management["tp2_atr_mult"]) * atr_value

    preview.update(
        {
            "planned_entry_price": float(price),
            "planned_stop_price": float(stop_price),
            "planned_tp1_price": float(tp1_price),
            "planned_tp2_price": float(tp2_price),
            "planned_suggested_entry_price": float(price),
            "planned_stop_loss_price": float(stop_price),
            "planned_take_profit_1": float(tp1_price),
            "planned_take_profit_2": float(tp2_price),
            "planned_stop_distance_atr": float(abs(stop_price - price) / atr_value),
            "planned_tp1_distance_atr": float(abs(tp1_price - price) / atr_value),
            "planned_tp2_distance_atr": float(abs(tp2_price - price) / atr_value),
        }
    )
    preview.update(
        build_execution_plan_overlay(
            state,
            spec,
            entry_price=float(price),
            stop_price=float(stop_price),
            tp1_price=float(tp1_price),
            tp2_price=float(tp2_price),
            risk_budget_multiplier=float(risk_budget_multiplier),
        )
    )
    preview["planned_trade_plan_summary"] = (
        f"{direction} entry={fmt_num(price)} stop={fmt_num(stop_price)} "
        f"tp1={fmt_num(tp1_price)} tp2={fmt_num(tp2_price)} posture={posture} "
        f"exec={preview.get('planned_margin_mode')}@{fmt_num(preview.get('planned_leverage'))}x "
        f"qty={fmt_num(preview.get('planned_qty'), 4)} risk={fmt_num(preview.get('planned_risk_amount_quote'))} "
        f"cost={fmt_num(preview.get('planned_estimated_total_cost'))} "
        f"atr={atr_participation_posture}/{atr_management_posture}"
    )
    return preview


def bar_body_strength(row: pd.Series) -> float:
    bar_range = safe_numeric(row.get("high")) - safe_numeric(row.get("low"))
    if pd.isna(bar_range) or bar_range <= 0:
        return 0.0
    body = abs(safe_numeric(row.get("close")) - safe_numeric(row.get("open")))
    return max(0.0, float(body / bar_range))


def close_location_strength(row: pd.Series, side: str) -> float:
    bar_range = safe_numeric(row.get("high")) - safe_numeric(row.get("low"))
    if pd.isna(bar_range) or bar_range <= 0:
        return 0.0
    if side_is_long(side):
        return max(0.0, min(1.0, (safe_numeric(row.get("close")) - safe_numeric(row.get("low"))) / bar_range))
    return max(0.0, min(1.0, (safe_numeric(row.get("high")) - safe_numeric(row.get("close"))) / bar_range))


def long_follow_through_snapshot(row: pd.Series, prev_row: pd.Series) -> Dict[str, Any]:
    entry_cfg = entry_filter_config()
    close_price = safe_numeric(row.get("close"))
    open_price = safe_numeric(row.get("open"))
    high_price = safe_numeric(row.get("high"))
    prev_open = safe_numeric(prev_row.get("open"))
    prev_close = safe_numeric(prev_row.get("close"))
    prev_high = safe_numeric(prev_row.get("high"))
    body_strength = bar_body_strength(row)
    close_strength = close_location_strength(row, "LONG")
    bar_range_atr = safe_numeric(row.get("bar_range_atr"))
    two_bar_range_atr = safe_numeric(row.get("two_bar_range_atr"))

    score = 0
    reasons: List[str] = []
    warnings: List[str] = []

    bullish_body = bool(close_price > open_price)
    body_supportive = bool(body_strength >= float(entry_cfg["quality_body_strength_min"]))
    close_above_prev_close = bool(close_price > prev_close)
    close_above_prev_high = bool(close_price > prev_high)
    high_above_prev_high = bool(high_price > prev_high)
    previous_bar_bullish = bool(prev_close > prev_open)
    close_near_high = bool(close_strength >= float(entry_cfg["long_follow_through_close_high_min"]))
    controlled_bar = bool(
        pd.isna(bar_range_atr)
        or bar_range_atr <= float(entry_cfg["long_follow_through_max_bar_range_atr"])
    )
    controlled_two_bar = bool(
        pd.isna(two_bar_range_atr)
        or two_bar_range_atr <= float(entry_cfg["long_follow_through_max_two_bar_range_atr"])
    )

    if bullish_body:
        score += 4
        reasons.append("long_follow_through_bullish_body")
    else:
        warnings.append("long_follow_through_no_bullish_body")

    if body_supportive:
        score += 5
        reasons.append("long_follow_through_body_supportive")
    else:
        warnings.append("long_follow_through_body_not_decisive")

    if close_above_prev_close:
        score += 4
        reasons.append("long_follow_through_above_prev_close")
    else:
        warnings.append("long_follow_through_not_above_prev_close")

    if close_above_prev_high:
        score += 6
        reasons.append("long_follow_through_close_above_prev_high")
    elif high_above_prev_high:
        score += 2
        warnings.append("long_follow_through_wick_only_break")
    else:
        warnings.append("long_follow_through_no_prev_high_break")

    if close_near_high:
        score += 4
        reasons.append("long_follow_through_close_near_high")
    else:
        warnings.append("long_follow_through_close_not_stable")

    if controlled_bar:
        score += 3
        reasons.append("long_follow_through_bar_not_overextended")
    else:
        warnings.append("long_follow_through_bar_overextended")

    if controlled_two_bar:
        score += 3
        reasons.append("long_follow_through_two_bar_not_overextended")
    else:
        warnings.append("long_follow_through_two_bar_extended")

    chase_risk = bool(
        (previous_bar_bullish and not close_above_prev_high)
        or (not controlled_bar and not close_near_high)
        or (not controlled_two_bar and not close_above_prev_high)
    )
    confirmed = bool(
        bullish_body
        and body_supportive
        and close_above_prev_close
        and (close_above_prev_high or not previous_bar_bullish)
        and not ((not controlled_bar and not close_near_high) or (not controlled_two_bar and not close_above_prev_high))
    )
    return {
        "score": int(score),
        "confirmed": confirmed,
        "chase_risk": chase_risk,
        "close_above_prev_high": close_above_prev_high,
        "overextended_bar": bool(not controlled_bar),
        "overextended_two_bar": bool(not controlled_two_bar),
        "previous_bar_bullish": previous_bar_bullish,
        "reasons": reasons,
        "warnings": warnings,
    }


def long_mid_follow_through_snapshot(
    row: pd.Series,
    prev_row: pd.Series,
    prev2_row: pd.Series,
) -> Dict[str, Any]:
    entry_cfg = entry_filter_config()
    prev2_close = safe_numeric(prev2_row.get("close"))
    prev_close = safe_numeric(prev_row.get("close"))
    close_price = safe_numeric(row.get("close"))
    prev_high = safe_numeric(prev_row.get("high"))

    prev_change = np.nan
    current_change = np.nan
    recovery_ratio = np.nan
    if not pd.isna(prev2_close) and prev2_close != 0:
        prev_change = (prev_close - prev2_close) / prev2_close
    if not pd.isna(prev_close) and prev_close != 0:
        current_change = (close_price - prev_close) / prev_close
    if not pd.isna(prev_change) and prev_change < 0 and not pd.isna(current_change):
        recovery_ratio = current_change / abs(prev_change) if abs(prev_change) > 0 else np.nan

    previous_bar_pulled_back = bool(not pd.isna(prev_change) and prev_change < 0)
    close_above_prev_high = bool(not pd.isna(prev_high) and close_price > prev_high)
    decay = bool(
        previous_bar_pulled_back
        and not close_above_prev_high
        and not pd.isna(recovery_ratio)
        and recovery_ratio < float(entry_cfg["long_mid_follow_through_recovery_ratio_min"])
    )

    score = 0
    reasons: List[str] = []
    warnings: List[str] = []
    if previous_bar_pulled_back:
        if close_above_prev_high:
            score += 10
            reasons.append("long_mid_follow_through_reclaims_prev_high")
        if not pd.isna(recovery_ratio) and recovery_ratio >= float(entry_cfg["long_mid_follow_through_recovery_ratio_min"]):
            score += 8
            reasons.append("long_mid_follow_through_recovery_ratio_ok")
        elif not pd.isna(recovery_ratio):
            warnings.append("long_mid_follow_through_recovery_too_weak")
        if decay:
            warnings.append("long_mid_follow_through_decay")

    return {
        "active": previous_bar_pulled_back,
        "score": int(score),
        "decay": decay,
        "recovery_ratio": None if pd.isna(recovery_ratio) else float(recovery_ratio),
        "close_above_prev_high": close_above_prev_high,
        "reasons": reasons,
        "warnings": warnings,
    }


def short_follow_through_snapshot(row: pd.Series, prev_row: pd.Series) -> Dict[str, Any]:
    entry_cfg = entry_filter_config()
    close_price = safe_numeric(row.get("close"))
    open_price = safe_numeric(row.get("open"))
    low_price = safe_numeric(row.get("low"))
    prev_open = safe_numeric(prev_row.get("open"))
    prev_close = safe_numeric(prev_row.get("close"))
    prev_low = safe_numeric(prev_row.get("low"))
    body_strength = bar_body_strength(row)
    close_strength = close_location_strength(row, "SHORT")
    bar_range_atr = safe_numeric(row.get("bar_range_atr"))

    score = 0
    reasons: List[str] = []
    warnings: List[str] = []

    bearish_body = bool(close_price < open_price)
    body_supportive = bool(body_strength >= float(entry_cfg["short_body_strength_min"]))
    close_near_low = bool(close_strength >= float(entry_cfg["short_close_location_min"]))
    close_below_prev_close = bool(close_price < prev_close)
    close_below_prev_low = bool(close_price < prev_low)
    low_below_prev_low = bool(low_price < prev_low)
    previous_bar_bearish = bool(prev_close < prev_open)
    controlled_bar = bool(
        pd.isna(bar_range_atr)
        or bar_range_atr <= float(entry_cfg["short_follow_through_max_bar_range_atr"])
    )

    if bearish_body:
        score += 4
        reasons.append("short_follow_through_bearish_body")
    else:
        warnings.append("short_follow_through_no_bearish_body")

    if body_supportive:
        score += 8
        reasons.append("short_follow_through_body_supportive")
    else:
        warnings.append("short_follow_through_body_not_decisive")

    if close_near_low:
        score += 8
        reasons.append("short_follow_through_close_near_low")
    else:
        warnings.append("short_follow_through_close_reclaimed")

    if close_below_prev_close:
        score += 4
        reasons.append("short_follow_through_below_prev_close")
    else:
        warnings.append("short_follow_through_not_below_prev_close")

    if close_below_prev_low:
        score += 6
        reasons.append("short_follow_through_close_below_prev_low")
    elif low_below_prev_low:
        score += 2
        warnings.append("short_follow_through_wick_only_break")
    else:
        warnings.append("short_follow_through_no_prev_low_break")

    if previous_bar_bearish:
        score += 4
        reasons.append("short_follow_through_two_bar_pressure")
    else:
        warnings.append("short_follow_through_prev_bar_not_bearish")

    if controlled_bar:
        score += 3
        reasons.append("short_follow_through_bar_not_overextended")
    else:
        warnings.append("short_follow_through_bar_overextended")

    confirmed = bool(
        body_supportive
        and close_near_low
        and close_below_prev_close
        and (close_below_prev_low or previous_bar_bearish)
        and controlled_bar
    )
    return {
        "score": int(score),
        "confirmed": confirmed,
        "close_below_prev_low": close_below_prev_low,
        "previous_bar_bearish": previous_bar_bearish,
        "overextended_bar": bool(not controlled_bar),
        "reasons": reasons,
        "warnings": warnings,
    }


def side_quality_snapshot(
    row: pd.Series,
    prev_row: pd.Series,
    prev2_row: pd.Series,
    side: str,
) -> Dict[str, Any]:
    entry_cfg = entry_filter_config()
    side = str(side).upper()
    atr_value = safe_numeric(row.get("atr"))
    bar_range_atr = safe_numeric(row.get("bar_range_atr"))
    body_strength = bar_body_strength(row)
    close_strength = close_location_strength(row, side)

    breakout_score = 0
    continuation_score = 0
    reasons: List[str] = []
    warnings: List[str] = []

    close_price = safe_numeric(row.get("close"))
    open_price = safe_numeric(row.get("open"))
    ema20 = safe_numeric(row.get("ema20"))
    ema50 = safe_numeric(row.get("ema50"))
    ema200 = safe_numeric(row.get("ema200"))
    sar_value = safe_numeric(row.get("sar"))
    adx_value = safe_numeric(row.get("adx"))
    prev_high = safe_numeric(prev_row.get("high"))
    prev_low = safe_numeric(prev_row.get("low"))
    prev_ema20 = safe_numeric(prev_row.get("ema20"))
    prev_ema50 = safe_numeric(prev_row.get("ema50"))
    prev_ema200 = safe_numeric(prev_row.get("ema200"))
    if body_strength >= float(entry_cfg["quality_body_strength_min"]):
        breakout_score += 10
        reasons.append(f"{side.lower()}_body_strength_supportive")
    else:
        warnings.append(f"{side.lower()}_body_strength_weak")

    if close_strength >= float(entry_cfg["quality_close_location_min"]):
        breakout_score += 5
        reasons.append(f"{side.lower()}_close_location_supportive")
    else:
        warnings.append(f"{side.lower()}_close_location_weak")

    range_ok = (
        not pd.isna(bar_range_atr)
        and float(entry_cfg["quality_bar_range_atr_min"]) <= bar_range_atr <= float(entry_cfg["quality_bar_range_atr_max"])
    )
    if range_ok:
        breakout_score += 5
        reasons.append(f"{side.lower()}_bar_range_quality_ok")
    else:
        warnings.append(f"{side.lower()}_bar_range_quality_not_ideal")

    if side_is_long(side):
        clean_stack = bool(close_price > ema20 > ema50 > ema200)
        stack_progressing = bool(ema20 > prev_ema20 and ema50 >= prev_ema50)
        prev_breakout = bool(close_price > prev_high and close_price > ema20 and close_price > open_price)
        sar_supportive = bool(not pd.isna(sar_value) and close_price > sar_value)
        follow_through = long_follow_through_snapshot(row, prev_row)
        mid_follow_through = long_mid_follow_through_snapshot(row, prev_row, prev2_row)
        if prev_breakout:
            breakout_score += 5
            reasons.append("long_breakout_above_prev_high")
        else:
            warnings.append("long_breakout_not_clean")
        if clean_stack:
            continuation_score += 10
            reasons.append("long_clean_ema_stack")
        else:
            warnings.append("long_ema_stack_not_clean")
        if stack_progressing:
            continuation_score += 10
            reasons.append("long_emas_rising")
        else:
            warnings.append("long_ema_slope_not_clean")
        if not pd.isna(adx_value) and adx_value >= float(entry_cfg["strong_adx"]):
            continuation_score += 5
            reasons.append("long_adx_supportive")
        if sar_supportive:
            continuation_score += 5
            reasons.append("long_sar_supportive")
        if follow_through["confirmed"]:
            continuation_score += 5
            reasons.append("long_follow_through_confirmed")
        else:
            warnings.append("long_follow_through_not_confirmed")
        if mid_follow_through["active"] and not mid_follow_through["decay"]:
            continuation_score += 5
            reasons.append("long_mid_follow_through_supportive")
        elif mid_follow_through["decay"]:
            warnings.append("long_mid_follow_through_decay")
    else:
        clean_stack = bool(close_price < ema20 < ema50 < ema200)
        macro_slope_down = bool(ema200 <= prev_ema200)
        stack_progressing = bool(ema20 < prev_ema20 and ema50 <= prev_ema50 and macro_slope_down)
        prev_breakout = bool(close_price < prev_low and close_price < ema20 and close_price < open_price)
        sar_supportive = bool(not pd.isna(sar_value) and close_price < sar_value)
        if prev_breakout:
            breakout_score += 5
            reasons.append("short_breakdown_below_prev_low")
        else:
            warnings.append("short_breakdown_not_clean")
        if clean_stack:
            continuation_score += 15
            reasons.append("short_clean_ema_stack")
        else:
            warnings.append("short_ema_stack_not_clean")
        if stack_progressing:
            continuation_score += 10
            reasons.append("short_emas_falling")
        else:
            warnings.append("short_ema_slope_not_clean")
        if macro_slope_down:
            continuation_score += 5
            reasons.append("short_macro_slope_down")
        else:
            warnings.append("short_macro_slope_not_clean")
        if not pd.isna(adx_value) and adx_value >= float(entry_cfg["short_trend_min_adx"]):
            continuation_score += 10
            reasons.append("short_adx_supportive")
        if sar_supportive:
            continuation_score += 10
            reasons.append("short_sar_supportive")
        follow_through = short_follow_through_snapshot(row, prev_row)
        if follow_through["confirmed"]:
            continuation_score += 5
            reasons.append("short_follow_through_confirmed")
        else:
            warnings.append("short_follow_through_not_confirmed")
    if side_is_long(side):
        short_follow_through = {
            "score": 0,
            "confirmed": False,
            "reasons": [],
            "warnings": [],
        }
    else:
        short_follow_through = follow_through
        follow_through = {
            "score": 0,
            "confirmed": False,
            "chase_risk": False,
            "close_above_prev_high": False,
            "overextended_bar": False,
            "overextended_two_bar": False,
            "previous_bar_bullish": False,
            "reasons": [],
            "warnings": [],
        }
        mid_follow_through = {
            "active": False,
            "score": 0,
            "decay": False,
            "recovery_ratio": None,
            "close_above_prev_high": False,
            "reasons": [],
            "warnings": [],
        }

    total_quality = breakout_score + continuation_score

    return {
        "breakout_quality_score": int(breakout_score),
        "continuation_quality_score": int(continuation_score),
        "long_mid_follow_through_active": bool(mid_follow_through.get("active", False)),
        "long_mid_follow_through_score": int(mid_follow_through.get("score", 0) or 0),
        "long_mid_follow_through_decay": bool(mid_follow_through.get("decay", False)),
        "long_mid_follow_through_recovery_ratio": mid_follow_through.get("recovery_ratio"),
        "long_mid_follow_through_close_above_prev_high": bool(mid_follow_through.get("close_above_prev_high", False)),
        "long_mid_follow_through_reasons": list(mid_follow_through.get("reasons", [])),
        "long_mid_follow_through_warnings": list(mid_follow_through.get("warnings", [])),
        "long_follow_through_score": int(follow_through.get("score", 0) or 0),
        "long_follow_through_confirmed": bool(follow_through.get("confirmed", False)),
        "long_chase_risk": bool(follow_through.get("chase_risk", False)),
        "long_follow_through_close_above_prev_high": bool(follow_through.get("close_above_prev_high", False)),
        "long_follow_through_overextended_bar": bool(follow_through.get("overextended_bar", False)),
        "long_follow_through_overextended_two_bar": bool(follow_through.get("overextended_two_bar", False)),
        "long_follow_through_previous_bar_bullish": bool(follow_through.get("previous_bar_bullish", False)),
        "long_follow_through_reasons": list(follow_through.get("reasons", [])),
        "long_follow_through_warnings": list(follow_through.get("warnings", [])),
        "short_follow_through_score": int(short_follow_through.get("score", 0) or 0),
        "short_follow_through_confirmed": bool(short_follow_through.get("confirmed", False)),
        "short_follow_through_close_below_prev_low": bool(short_follow_through.get("close_below_prev_low", False)),
        "short_follow_through_previous_bar_bearish": bool(short_follow_through.get("previous_bar_bearish", False)),
        "short_follow_through_overextended_bar": bool(short_follow_through.get("overextended_bar", False)),
        "short_follow_through_reasons": list(short_follow_through.get("reasons", [])),
        "short_follow_through_warnings": list(short_follow_through.get("warnings", [])),
        "body_strength": float(body_strength),
        "close_location_strength": float(close_strength),
        "quality_total_score": int(total_quality),
        "entry_quality_label": "unknown",
        "quality_reasons": reasons,
        "quality_warnings": warnings,
        "quality_warning_count": int(len(warnings)),
        "clean_trend_alignment": bool(clean_stack and stack_progressing),
        "sar_supportive": bool(sar_supportive),
        "range_quality_ok": bool(range_ok),
    }


def selected_side_quality(signal: Dict[str, Any]) -> Dict[str, Any]:
    direction = signal.get("direction")
    if direction == "LONG":
        return dict(signal.get("long_quality", {}))
    if direction == "SHORT":
        return dict(signal.get("short_quality", {}))
    return {}


def derive_entry_quality_label(
    quality: Dict[str, Any],
    directional_score: int,
    side: str,
    market_state: Optional[str] = None,
) -> str:
    entry_cfg = entry_filter_config()
    side_key = str(side).upper()
    market_state_key = str(market_state or "").lower()
    breakout_score = int(quality.get("breakout_quality_score", 0) or 0)
    continuation_score = int(quality.get("continuation_quality_score", 0) or 0)
    warning_count = int(quality.get("quality_warning_count", len(quality.get("quality_warnings", []))) or 0)
    adjusted_quality = int(quality.get("quality_total_score", 0) or 0) - warning_count * 4
    clean_trend_alignment = bool(quality.get("clean_trend_alignment", False))
    sar_supportive = bool(quality.get("sar_supportive", False))
    body_strength = float(quality.get("body_strength", 0.0) or 0.0)

    strong_continuation_min = int(entry_cfg["strong_continuation_quality_min"])
    strong_score_min = 90
    if side_key == "SHORT":
        strong_continuation_min = max(strong_continuation_min, int(entry_cfg["short_trend_follow_through_continuation_min"]))
        strong_score_min = 110

    if (
        breakout_score >= int(entry_cfg["strong_breakout_quality_min"])
        and continuation_score >= strong_continuation_min
        and directional_score >= strong_score_min
        and warning_count == 0
        and adjusted_quality >= int(entry_cfg["quality_strong_label_min"])
        and bool(continuation_score >= strong_continuation_min + 12 or side_key != "LONG")
        and clean_trend_alignment
        and sar_supportive
        and bool(quality.get("long_follow_through_confirmed", False) or side_key != "LONG")
        and not bool(quality.get("long_chase_risk", False) if side_key == "LONG" else False)
        and not bool(quality.get("long_mid_follow_through_decay", False) if side_key == "LONG" else False)
        and bool(quality.get("long_follow_through_close_above_prev_high", False) or side_key != "LONG")
        and bool(body_strength >= 0.60 or side_key != "LONG")
        and bool(quality.get("short_follow_through_confirmed", False) or side_key != "SHORT")
        and bool(market_state_key != "mixed" or warning_count == 0)
        and bool(market_state_key != "mixed" or breakout_score >= int(entry_cfg["mixed_strong_breakout_quality_min"]))
        and bool(market_state_key != "mixed" or continuation_score >= int(entry_cfg["mixed_strong_continuation_quality_min"]))
    ):
        return "strong"

    if (
        breakout_score >= int(entry_cfg["acceptable_breakout_quality_min"])
        and continuation_score >= int(entry_cfg["acceptable_continuation_quality_min"])
        and directional_score >= 70
        and warning_count <= int(entry_cfg["acceptable_warning_max"])
        and adjusted_quality >= int(entry_cfg["quality_acceptable_label_min"])
    ):
        return "acceptable"

    return "weak"


def normalize_reason_list(values: List[str]) -> List[str]:
    seen: set[str] = set()
    normalized: List[str] = []
    for value in values:
        key = str(value).strip()
        if not key or key in seen:
            continue
        seen.add(key)
        normalized.append(key)
    return normalized


def signal_detail(df: pd.DataFrame, i: int) -> Dict[str, Any]:
    r = df.iloc[i]
    p = df.iloc[i - 1]
    p2 = df.iloc[i - 2]
    entry_cfg = entry_filter_config()
    long_quality = side_quality_snapshot(r, p, p2, "LONG")
    short_quality = side_quality_snapshot(r, p, p2, "SHORT")

    long_score = 0
    short_score = 0
    long_reasons: List[str] = []
    short_reasons: List[str] = []
    long_breakdown = empty_signal_breakdown()
    short_breakdown = empty_signal_breakdown()

    if r.close > r.ema200:
        long_score += 20
        long_breakdown["macro_trend_score"] += 20
        long_reasons.append("price_above_ema200")
    if r.ema20 > r.ema50:
        long_score += 20
        long_breakdown["ema_structure_score"] += 20
        long_reasons.append("ema20_above_ema50")
    if r.adx > entry_cfg["strong_adx"]:
        long_score += 15
        long_breakdown["momentum_score"] += 15
        long_reasons.append("adx_strong")
    if 45 < r.rsi < 62:
        long_score += 10
        long_breakdown["momentum_score"] += 10
        long_reasons.append("rsi_long_zone")
    if not pd.isna(r.get("sar")) and r.close > r.sar:
        long_score += 10
        long_breakdown["sar_trend_score"] += 10
        long_reasons.append("sar_below_price")
    if LONG_PULLBACK_SCORE_ENABLED and p.low < p.ema50 and r.close > r.ema50:
        long_score += 25
        long_breakdown["pullback_trigger_score"] += 25
        long_reasons.append("pullback_reclaim_ema50")
    if r.close > r.ema20:
        long_score += 10
        long_breakdown["price_position_score"] += 10
        long_reasons.append("close_above_ema20")
    long_breakout_bonus = 0
    if long_quality["breakout_quality_score"] >= entry_cfg["strong_breakout_quality_min"]:
        long_breakout_bonus = 10
    elif long_quality["breakout_quality_score"] >= entry_cfg["base_min_breakout_quality_score"]:
        long_breakout_bonus = 5
    if long_breakout_bonus > 0:
        long_score += int(long_breakout_bonus)
        long_breakdown["breakout_quality_score"] += int(long_breakout_bonus)
        long_reasons.append("long_breakout_quality_supportive")

    long_continuation_bonus = 0
    if (
        long_quality["continuation_quality_score"] >= entry_cfg["strong_continuation_quality_min"]
        and bool(long_quality.get("long_follow_through_confirmed", False))
        and not bool(long_quality.get("long_mid_follow_through_decay", False))
    ):
        long_continuation_bonus = 10
    elif long_quality["continuation_quality_score"] >= entry_cfg["base_min_continuation_quality_score"]:
        long_continuation_bonus = 5
    if long_continuation_bonus > 0:
        long_score += int(long_continuation_bonus)
        long_breakdown["continuation_quality_score"] += int(long_continuation_bonus)
        long_reasons.append("long_continuation_quality_supportive")

    if r.close < r.ema200:
        short_score += 20
        short_breakdown["macro_trend_score"] += 20
        short_reasons.append("price_below_ema200")
    if r.ema20 < r.ema50:
        short_score += 20
        short_breakdown["ema_structure_score"] += 20
        short_reasons.append("ema20_below_ema50")
    if r.adx > entry_cfg["strong_adx"]:
        short_score += 15
        short_breakdown["momentum_score"] += 15
        short_reasons.append("adx_strong")
    if 38 < r.rsi < 55:
        short_score += 10
        short_breakdown["momentum_score"] += 10
        short_reasons.append("rsi_short_zone")
    if not pd.isna(r.get("sar")) and r.close < r.sar:
        short_score += 10
        short_breakdown["sar_trend_score"] += 10
        short_reasons.append("sar_above_price")
    if SHORT_PULLBACK_SCORE_ENABLED and p.high > p.ema50 and r.close < r.ema50:
        short_score += 25
        short_breakdown["pullback_trigger_score"] += 25
        short_reasons.append("rejection_below_ema50")
    if r.close < r.ema20:
        short_score += 10
        short_breakdown["price_position_score"] += 10
        short_reasons.append("close_below_ema20")
    short_breakout_bonus = 0
    if short_quality["breakout_quality_score"] >= int(entry_cfg["short_min_breakout_quality_score"]) + 10:
        short_breakout_bonus = 10
    elif short_quality["breakout_quality_score"] >= entry_cfg["short_min_breakout_quality_score"]:
        short_breakout_bonus = 5
    if short_breakout_bonus > 0:
        short_score += int(short_breakout_bonus)
        short_breakdown["breakout_quality_score"] += int(short_breakout_bonus)
        short_reasons.append("short_breakout_quality_supportive")

    short_continuation_bonus = 0
    if (
        short_quality["continuation_quality_score"] >= entry_cfg["short_trend_follow_through_continuation_min"]
        and bool(short_quality.get("short_follow_through_confirmed", False))
    ):
        short_continuation_bonus = 15
    elif short_quality["continuation_quality_score"] >= entry_cfg["short_min_continuation_quality_score"]:
        short_continuation_bonus = 8
    if short_continuation_bonus > 0:
        short_score += int(short_continuation_bonus)
        short_breakdown["continuation_quality_score"] += int(short_continuation_bonus)
        short_reasons.append("short_continuation_quality_supportive")

    long_quality = dict(long_quality)
    short_quality = dict(short_quality)
    long_quality["entry_quality_label"] = derive_entry_quality_label(long_quality, int(long_score), "LONG", market_state=r.state)
    short_quality["entry_quality_label"] = derive_entry_quality_label(short_quality, int(short_score), "SHORT", market_state=r.state)

    if long_score > short_score:
        direction = "LONG" if long_score >= 60 else None
        score = int(long_score)
        reasons = normalize_reason_list(long_reasons + long_quality["quality_reasons"])
    elif short_score > long_score:
        direction = "SHORT" if short_score >= 60 else None
        score = int(short_score)
        reasons = normalize_reason_list(short_reasons + short_quality["quality_reasons"])
    else:
        direction = None
        score = int(max(long_score, short_score))
        reasons = ["balanced_signal"] if score > 0 else []

    selected_breakdown = empty_signal_breakdown()
    sar_trend_alignment = None
    selected_quality = {}
    if direction == "LONG":
        selected_breakdown = dict(long_breakdown)
        sar_trend_alignment = bool(not pd.isna(r.get("sar")) and r.close > r.sar)
        selected_quality = dict(long_quality)
    elif direction == "SHORT":
        selected_breakdown = dict(short_breakdown)
        sar_trend_alignment = bool(not pd.isna(r.get("sar")) and r.close < r.sar)
        selected_quality = dict(short_quality)

    return {
        "direction": direction,
        "score": score,
        "long_score": int(long_score),
        "short_score": int(short_score),
        "long_breakdown": long_breakdown,
        "short_breakdown": short_breakdown,
        "selected_breakdown": selected_breakdown,
        "sar_trend_alignment": sar_trend_alignment,
        "long_reasons": normalize_reason_list(long_reasons + long_quality["quality_reasons"]),
        "short_reasons": normalize_reason_list(short_reasons + short_quality["quality_reasons"]),
        "long_quality": long_quality,
        "short_quality": short_quality,
        "selected_breakout_quality_score": int(selected_quality.get("breakout_quality_score", 0) or 0),
        "selected_continuation_quality_score": int(selected_quality.get("continuation_quality_score", 0) or 0),
        "selected_entry_quality_label": selected_quality.get("entry_quality_label"),
        "selected_clean_trend_alignment": bool(selected_quality.get("clean_trend_alignment", False)),
        "selected_quality_warnings": list(selected_quality.get("quality_warnings", [])),
        "long_pullback_score_enabled": bool(LONG_PULLBACK_SCORE_ENABLED),
        "short_pullback_score_enabled": bool(SHORT_PULLBACK_SCORE_ENABLED),
        "reasons": reasons,
    }


def long_trend_chase_filter_detail(row: pd.Series, signal: Dict[str, Any]) -> Dict[str, Any]:
    entry_cfg = entry_filter_config()
    extension_atr = np.nan
    extension_pct = np.nan
    bar_range_atr = np.nan
    prev_bar_range_atr = np.nan
    two_bar_range_atr = np.nan
    triggered = False
    block_reason = None

    if (
        not entry_cfg["enable_long_trend_chase_filter"]
        or (
            not LONG_TREND_CHASE_FILTER_EMA_ENABLED
            and not LONG_TREND_CHASE_FILTER_BAR_EXPANSION_ENABLED
        )
    ):
        return {
            "triggered": False,
            "block_reason": None,
            "extension_atr": extension_atr,
            "extension_pct": extension_pct,
            "bar_range_atr": bar_range_atr,
            "prev_bar_range_atr": prev_bar_range_atr,
            "two_bar_range_atr": two_bar_range_atr,
        }

    if row.get("state") != "trend" or signal.get("direction") != "LONG":
        return {
            "triggered": False,
            "block_reason": None,
            "extension_atr": extension_atr,
            "extension_pct": extension_pct,
            "bar_range_atr": bar_range_atr,
            "prev_bar_range_atr": prev_bar_range_atr,
            "two_bar_range_atr": two_bar_range_atr,
        }

    close = float(row["close"])
    ema20 = float(row["ema20"]) if not pd.isna(row["ema20"]) else np.nan
    atr_value = float(row["atr"]) if not pd.isna(row["atr"]) else np.nan

    if not pd.isna(ema20) and ema20 > 0:
        extension_pct = close / ema20 - 1.0
    if not pd.isna(ema20) and not pd.isna(atr_value) and atr_value > 0:
        extension_atr = (close - ema20) / atr_value
    if "bar_range_atr" in row and not pd.isna(row["bar_range_atr"]):
        bar_range_atr = float(row["bar_range_atr"])
    if "prev_bar_range_atr" in row and not pd.isna(row["prev_bar_range_atr"]):
        prev_bar_range_atr = float(row["prev_bar_range_atr"])
    if "two_bar_range_atr" in row and not pd.isna(row["two_bar_range_atr"]):
        two_bar_range_atr = float(row["two_bar_range_atr"])

    over_pct = not pd.isna(extension_pct) and extension_pct >= entry_cfg["long_trend_max_ema20_extension_pct"]
    over_atr = not pd.isna(extension_atr) and extension_atr >= entry_cfg["long_trend_max_ema20_extension_atr"]
    if LONG_TREND_CHASE_FILTER_EMA_ENABLED and (over_pct or over_atr):
        triggered = True
        block_reason = "long_trend_entry_overextended_ema"

    expansion_now = not pd.isna(bar_range_atr) and bar_range_atr >= entry_cfg["long_trend_max_bar_range_atr"]
    expansion_two_bar = not pd.isna(two_bar_range_atr) and two_bar_range_atr >= entry_cfg["long_trend_max_two_bar_range_atr"]
    if LONG_TREND_CHASE_FILTER_BAR_EXPANSION_ENABLED and not triggered and (expansion_now or expansion_two_bar):
        triggered = True
        block_reason = "long_trend_entry_overextended_bar_expansion"

    return {
        "triggered": triggered,
        "block_reason": block_reason,
        "extension_atr": None if pd.isna(extension_atr) else float(extension_atr),
        "extension_pct": None if pd.isna(extension_pct) else float(extension_pct),
        "bar_range_atr": None if pd.isna(bar_range_atr) else float(bar_range_atr),
        "prev_bar_range_atr": None if pd.isna(prev_bar_range_atr) else float(prev_bar_range_atr),
        "two_bar_range_atr": None if pd.isna(two_bar_range_atr) else float(two_bar_range_atr),
    }


def trade_gate(row: pd.Series, state: Dict[str, Any], signal: Dict[str, Any]) -> Dict[str, Any]:
    entry_cfg = entry_filter_config()
    strategy_context = strategy_context_from_row(row)
    policy = symbol_policy_for_spec()
    symbol = str(active_symbol_spec().get("symbol", ""))
    allow = True
    reasons: List[str] = []

    direction = signal["direction"]
    score = signal["score"]
    market = row["state"]
    threshold_used = strategy_context.get("score_threshold")
    atr_pct = float(row["atr_pct"]) if not pd.isna(row["atr_pct"]) else np.nan
    atr_regime_label = classify_atr_regime_label(atr_pct)
    now_ts = pd.Timestamp(row["time"])
    market_state_block = False
    mixed_stricter_filter_triggered = False
    short_extra_filter_triggered = False

    if direction is None:
        allow = False
        reasons.append("no_valid_direction")
    else:
        if not policy["enable_trading"] or policy["observer_only"]:
            allow = False
            reasons.append("symbol_policy_observer_only")
        elif direction == "LONG" and not policy["allow_long"]:
            allow = False
            reasons.append("symbol_policy_long_disabled")
        elif direction == "SHORT" and not policy["allow_short"]:
            allow = False
            reasons.append("symbol_policy_short_disabled")

    if pd.isna(atr_pct):
        allow = False
        reasons.append("atr_unavailable")
    else:
        if atr_pct < entry_cfg["vol_min_atr_pct"]:
            allow = False
            reasons.append("volatility_too_low")
        if atr_pct > entry_cfg["vol_max_atr_pct"]:
            allow = False
            reasons.append("volatility_too_high")

    if not strategy_context["allow_trades"]:
        allow = False
        market_state_block = True
        reasons.append("market_state_strategy_disabled")

    if threshold_used is not None and score < threshold_used:
        allow = False
        reasons.append(f"score_below_{market}_strategy_threshold")

    sar_alignment_required = strategy_context["sar_alignment_required"] and entry_cfg["require_sar_trend_alignment"]
    if direction is not None and sar_alignment_required and not bool(signal.get("sar_trend_alignment")):
        allow = False
        reasons.append("sar_trend_misaligned")

    if direction is not None:
        selected_breakout_quality_score = int(signal.get("selected_breakout_quality_score", 0) or 0)
        selected_continuation_quality_score = int(signal.get("selected_continuation_quality_score", 0) or 0)
        selected_entry_quality_label = str(signal.get("selected_entry_quality_label") or "unknown")
        selected_clean_trend_alignment = bool(signal.get("selected_clean_trend_alignment", False))
        selected_quality_warnings = list(signal.get("selected_quality_warnings", []))
        selected_warning_count = int(len(selected_quality_warnings))

        if selected_entry_quality_label == "weak":
            allow = False
            reasons.append("entry_quality_weak")

        if selected_breakout_quality_score < int(entry_cfg["base_min_breakout_quality_score"]):
            allow = False
            reasons.append("breakout_quality_too_weak")

        if selected_continuation_quality_score < int(entry_cfg["base_min_continuation_quality_score"]):
            allow = False
            reasons.append("continuation_quality_too_weak")

        if market == "mixed":
            if not selected_clean_trend_alignment:
                allow = False
                mixed_stricter_filter_triggered = True
                reasons.append("mixed_no_clean_trend_alignment")
            if pd.isna(row.get("adx")) or float(row["adx"]) < float(entry_cfg["mixed_min_adx"]):
                allow = False
                mixed_stricter_filter_triggered = True
                reasons.append("mixed_adx_too_low")
            if not bool(signal.get("sar_trend_alignment")):
                allow = False
                mixed_stricter_filter_triggered = True
                reasons.append("mixed_sar_not_supportive")
            if selected_breakout_quality_score < int(entry_cfg["mixed_min_breakout_quality_score"]):
                allow = False
                mixed_stricter_filter_triggered = True
                reasons.append("mixed_breakout_quality_too_weak")
            if selected_continuation_quality_score < int(entry_cfg["mixed_min_continuation_quality_score"]):
                allow = False
                mixed_stricter_filter_triggered = True
                reasons.append("mixed_continuation_quality_too_weak")
            if selected_warning_count > int(entry_cfg["mixed_max_warning_count"]):
                allow = False
                mixed_stricter_filter_triggered = True
                reasons.append("mixed_quality_warnings_too_many")
            if (
                atr_regime_label == "low"
                and bool(entry_cfg.get("enable_mixed_low_atr_high_score_guard", False))
                and score >= int(entry_cfg.get("mixed_low_atr_high_score_min", 90) or 90)
                and selected_entry_quality_label != "strong"
            ):
                allow = False
                mixed_stricter_filter_triggered = True
                reasons.append("mixed_low_atr_high_score_requires_strong_entry")

        if direction == "LONG":
            long_quality = signal.get("long_quality", {})
            long_follow_through_score = int(long_quality.get("long_follow_through_score", 0) or 0)
            long_follow_through_confirmed = bool(long_quality.get("long_follow_through_confirmed", False))
            long_chase_risk = bool(long_quality.get("long_chase_risk", False))
            long_mid_follow_through_active = bool(long_quality.get("long_mid_follow_through_active", False))
            long_mid_follow_through_decay = bool(long_quality.get("long_mid_follow_through_decay", False))
            long_follow_through_close_above_prev_high = bool(
                long_quality.get("long_follow_through_close_above_prev_high", False)
            )
            long_follow_through_overextended_bar = bool(
                long_quality.get("long_follow_through_overextended_bar", False)
            )
            if (
                market == "trend"
                and long_chase_risk
                and not long_follow_through_confirmed
            ):
                allow = False
                reasons.append("long_trend_entry_too_stretched")
            if (
                market == "trend"
                and long_follow_through_score < int(entry_cfg["long_follow_through_score_min"])
                and not long_follow_through_close_above_prev_high
            ):
                allow = False
                reasons.append("long_follow_through_not_confirmed")
            if (
                market == "trend"
                and long_follow_through_overextended_bar
                and not long_follow_through_close_above_prev_high
            ):
                allow = False
                reasons.append("long_trend_follow_through_too_weak")
            if market == "trend" and long_mid_follow_through_decay:
                allow = False
                reasons.append("long_trend_mid_follow_through_too_weak")
            if (
                symbol == "ETH/USDT:USDT"
                and selected_entry_quality_label == "acceptable"
                and selected_clean_trend_alignment
                and not long_mid_follow_through_active
                and not long_mid_follow_through_decay
                and market in {"trend", "mixed"}
            ):
                allow = False
                if market == "mixed":
                    mixed_stricter_filter_triggered = True
                reasons.append("eth_long_continuation_not_clean_enough")
            if (
                symbol == "BTC/USDT:USDT"
                and market == "trend"
                and selected_entry_quality_label == "acceptable"
                and score >= 90
                and not long_mid_follow_through_active
            ):
                allow = False
                reasons.append("btc_long_follow_through_not_stable")
            if (
                market == "mixed"
                and selected_continuation_quality_score < 24
                and selected_warning_count > 1
            ):
                allow = False
                mixed_stricter_filter_triggered = True
                reasons.append("mixed_long_continuation_not_clean_enough")

        if direction == "SHORT":
            short_min_adx = (
                float(entry_cfg["short_mixed_min_adx"])
                if market == "mixed"
                else float(entry_cfg["short_trend_min_adx"])
            )
            short_quality = signal.get("short_quality", {})
            short_warning_count = int(
                short_quality.get("quality_warning_count", len(short_quality.get("quality_warnings", []))) or 0
            )
            short_body_strength = float(short_quality.get("body_strength", 0.0) or 0.0)
            short_close_strength = float(short_quality.get("close_location_strength", 0.0) or 0.0)
            short_follow_through_score = int(short_quality.get("short_follow_through_score", 0) or 0)
            short_follow_through_confirmed = bool(short_quality.get("short_follow_through_confirmed", False))
            short_follow_through_close_below_prev_low = bool(
                short_quality.get("short_follow_through_close_below_prev_low", False)
            )
            short_follow_through_overextended_bar = bool(
                short_quality.get("short_follow_through_overextended_bar", False)
            )
            short_follow_through_min = (
                int(entry_cfg["short_mixed_follow_through_continuation_min"])
                if market == "mixed"
                else int(entry_cfg["short_trend_follow_through_continuation_min"])
            )
            short_warning_limit = (
                int(entry_cfg["short_warning_max_mixed"])
                if market == "mixed"
                else int(entry_cfg["short_warning_max_trend"])
            )
            if not bool(short_quality.get("clean_trend_alignment", False)):
                allow = False
                short_extra_filter_triggered = True
                reasons.append("short_structure_not_clean")
            if pd.isna(row.get("adx")) or float(row["adx"]) < short_min_adx:
                allow = False
                short_extra_filter_triggered = True
                reasons.append("short_adx_too_low")
            if not bool(short_quality.get("sar_supportive", False)):
                allow = False
                short_extra_filter_triggered = True
                reasons.append("short_sar_not_supportive")
            if selected_breakout_quality_score < int(entry_cfg["short_min_breakout_quality_score"]):
                allow = False
                short_extra_filter_triggered = True
                reasons.append("short_breakout_quality_too_weak")
            if selected_continuation_quality_score < int(entry_cfg["short_min_continuation_quality_score"]):
                allow = False
                short_extra_filter_triggered = True
                reasons.append("short_continuation_quality_too_weak")
            if selected_continuation_quality_score < short_follow_through_min:
                allow = False
                short_extra_filter_triggered = True
                reasons.append("short_follow_through_too_weak")
            if (
                market == "trend"
                and (not short_follow_through_confirmed)
                and (not short_follow_through_close_below_prev_low)
                and short_follow_through_score < 29
            ):
                allow = False
                short_extra_filter_triggered = True
                reasons.append("short_follow_through_not_confirmed")
            if (
                market == "trend"
                and short_follow_through_overextended_bar
                and short_close_strength < 0.94
            ):
                allow = False
                short_extra_filter_triggered = True
                reasons.append("short_trend_follow_through_too_weak")
            if short_body_strength < float(entry_cfg["short_body_strength_min"]):
                allow = False
                short_extra_filter_triggered = True
                reasons.append("short_body_strength_too_weak")
            if short_close_strength < float(entry_cfg["short_close_location_min"]):
                allow = False
                short_extra_filter_triggered = True
                reasons.append("short_close_location_too_weak")
            if short_warning_count > short_warning_limit:
                allow = False
                short_extra_filter_triggered = True
                reasons.append("short_quality_warning_overload")
            if market == "mixed" and not short_quality.get("range_quality_ok", False):
                allow = False
                mixed_stricter_filter_triggered = True
                short_extra_filter_triggered = True
                reasons.append("mixed_breakout_quality_too_weak")
            if market == "mixed" and short_warning_count > int(entry_cfg["mixed_short_warning_max"]):
                allow = False
                mixed_stricter_filter_triggered = True
                short_extra_filter_triggered = True
                reasons.append("mixed_short_quality_warning_overload")
            if market == "mixed" and not short_follow_through_confirmed:
                allow = False
                mixed_stricter_filter_triggered = True
                short_extra_filter_triggered = True
                reasons.append("mixed_short_follow_through_not_confirmed")
            if market == "mixed" and short_follow_through_score < int(entry_cfg["mixed_short_follow_through_score_min"]):
                allow = False
                mixed_stricter_filter_triggered = True
                short_extra_filter_triggered = True
                reasons.append("mixed_short_follow_through_too_weak")
            if market == "mixed" and (pd.isna(row.get("adx")) or float(row["adx"]) < float(entry_cfg["mixed_short_min_adx_strict"])):
                allow = False
                mixed_stricter_filter_triggered = True
                short_extra_filter_triggered = True
                reasons.append("mixed_short_adx_not_strong_enough")
            if (
                market == "trend"
                and atr_regime_label == "low"
                and bool(entry_cfg.get("enable_low_atr_short_extreme_score_guard", False))
                and score >= int(entry_cfg.get("low_atr_short_extreme_score_min", 100) or 100)
                and selected_entry_quality_label != "strong"
            ):
                allow = False
                short_extra_filter_triggered = True
                reasons.append("low_atr_short_extreme_score_requires_strong_entry")
        else:
            selected_quality_warnings = selected_quality_warnings

    long_trend_chase_filter = long_trend_chase_filter_detail(row, signal)
    if long_trend_chase_filter["triggered"]:
        allow = False
        reasons.append("long_trend_chase_block")

    risk_guard = risk_guard_status(state, now_ts)
    if risk_guard["risk_guard_active"]:
        allow = False
        pause_ts = pd.Timestamp(risk_guard["paused_until"], tz="UTC")
        reasons.append(f"paused_until_{pause_ts.strftime('%Y-%m-%d_%H:%M')}UTC")

    if state.get("open_position"):
        allow = False
        reasons.append("position_already_open")

    if state.get("balance", START_BALANCE) <= 0:
        allow = False
        reasons.append("balance_depleted")

    reasons = normalize_reason_list(reasons)
    reject_reasons = list(reasons)
    primary_block_reason = reject_reasons[0] if reject_reasons else None
    if primary_block_reason == "long_trend_chase_block":
        primary_block_reason = long_trend_chase_filter["block_reason"]

    return {
        "allow": allow,
        "reasons": reject_reasons,
        "reject_reason": primary_block_reason,
        "reject_reasons": reject_reasons,
        "state_reason": row.get("state_reason"),
        "threshold_used": threshold_used,
        "strategy_type": strategy_context["strategy_type"],
        "strategy_description": strategy_context["description"],
        "market_state_block": bool(market_state_block),
        "mixed_stricter_filter_triggered": bool(mixed_stricter_filter_triggered),
        "short_extra_filter_triggered": bool(short_extra_filter_triggered),
        "sar_alignment_required": bool(sar_alignment_required),
        "sar_trend_alignment": signal.get("sar_trend_alignment"),
        "primary_block_reason": primary_block_reason,
        "decisive_filter": primary_block_reason,
        "selected_breakout_quality_score": int(signal.get("selected_breakout_quality_score", 0) or 0),
        "selected_continuation_quality_score": int(signal.get("selected_continuation_quality_score", 0) or 0),
        "selected_entry_quality_label": signal.get("selected_entry_quality_label"),
        "selected_clean_trend_alignment": bool(signal.get("selected_clean_trend_alignment", False)),
        "selected_quality_warnings": list(signal.get("selected_quality_warnings", [])),
        "symbol_policy": policy,
        "symbol_policy_summary": symbol_policy_summary_text(),
        "symbol_policy_blocked": any(str(reason).startswith("symbol_policy_") for reason in reject_reasons),
        "long_trend_chase_filter_enabled": bool(entry_cfg["enable_long_trend_chase_filter"]),
        "long_trend_chase_filter_triggered": bool(long_trend_chase_filter["triggered"]),
        "long_trend_chase_block_reason": long_trend_chase_filter["block_reason"],
        "long_trend_chase_extension_atr": long_trend_chase_filter["extension_atr"],
        "long_trend_chase_extension_pct": long_trend_chase_filter["extension_pct"],
        "long_trend_chase_bar_range_atr": long_trend_chase_filter["bar_range_atr"],
        "long_trend_chase_prev_bar_range_atr": long_trend_chase_filter["prev_bar_range_atr"],
        "long_trend_chase_two_bar_range_atr": long_trend_chase_filter["two_bar_range_atr"],
    }


def current_balance_drawdown_pct(state: Dict[str, Any]) -> float:
    peak_balance = float(state.get("peak_balance", START_BALANCE) or 0.0)
    balance = float(state.get("balance", START_BALANCE) or 0.0)
    if peak_balance <= 0:
        return 0.0
    return max(0.0, (peak_balance - balance) / peak_balance * 100.0)


def risk_guard_status(state: Dict[str, Any], now_ts: Optional[pd.Timestamp] = None) -> Dict[str, Any]:
    if now_ts is None:
        now_ts = pd.Timestamp.now(tz="UTC")
    else:
        now_ts = pd.Timestamp(now_ts)
        if now_ts.tzinfo is None:
            now_ts = now_ts.tz_localize("UTC")
        else:
            now_ts = now_ts.tz_convert("UTC")

    ensure_daily_risk_bucket(state, now_ts)
    paused_until = state.get("paused_until")
    pause_reason = state.get("pause_reason")
    pause_remaining_hours = 0.0
    risk_guard_active = False

    if paused_until:
        try:
            pause_ts = pd.Timestamp(paused_until)
            if pause_ts.tzinfo is None:
                pause_ts = pause_ts.tz_localize("UTC")
            else:
                pause_ts = pause_ts.tz_convert("UTC")

            if now_ts < pause_ts:
                risk_guard_active = True
                pause_remaining_hours = max(0.0, float((pause_ts - now_ts) / pd.Timedelta(hours=1)))
                paused_until = to_iso(pause_ts)
            else:
                state["paused_until"] = None
                state["pause_reason"] = None
                state["strategy_pause_reason"] = None
                paused_until = None
                pause_reason = None
        except Exception:
            state["paused_until"] = None
            state["pause_reason"] = None
            state["strategy_pause_reason"] = None
            paused_until = None
            pause_reason = None

    balance_drawdown_pct = float(current_balance_drawdown_pct(state))
    drawdown_fraction = balance_drawdown_pct / 100.0
    risk = risk_config()
    state["recent_loss_streak_hit"] = int(state.get("consecutive_losses", 0)) >= int(risk["max_consecutive_losses"])
    state["daily_loss_limit_hit"] = float(state.get("daily_realized_pnl", 0.0)) <= -START_BALANCE * float(risk["daily_loss_limit_pct"])

    return {
        "consecutive_losses": int(state.get("consecutive_losses", 0)),
        "current_drawdown_pct": balance_drawdown_pct,
        "current_balance_drawdown_pct": balance_drawdown_pct,
        "daily_realized_pnl": float(state.get("daily_realized_pnl", 0.0)),
        "daily_loss_limit_hit": bool(state.get("daily_loss_limit_hit", False)),
        "recent_loss_streak_hit": bool(state.get("recent_loss_streak_hit", False)),
        "max_drawdown_limit_hit": bool(drawdown_fraction >= float(risk["max_drawdown_pct"])),
        "market_state_block": bool(state.get("market_state_block", False)),
        "paused_until": paused_until,
        "pause_reason": pause_reason,
        "pause_remaining_hours": float(pause_remaining_hours),
        "risk_guard_active": bool(risk_guard_active),
        "risk_guard_reason": pause_reason if risk_guard_active else None,
        "strategy_pause_reason": state.get("strategy_pause_reason") or pause_reason,
    }

# ------------------------
# Persistent state
# ------------------------


def default_state() -> Dict[str, Any]:
    return default_state_for_spec(active_symbol_spec())


def default_state_store() -> Dict[str, Any]:
    return {
        "version": "v4_multi_symbol_pools",
        "symbol_states": {},
        "pool_state": default_pool_state(),
        "research_guardrails": default_research_guardrail_state(),
        "system_stability_monitor": default_system_stability_monitor_state(),
        "module_inventory": copy.deepcopy(MODULE_CLASSIFICATION),
    }


def load_state_store() -> Dict[str, Any]:
    if not os.path.exists(STATE_FILE):
        return upgrade_state_store_structure(default_state_store())
    try:
        with open(STATE_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
    except Exception:
        return upgrade_state_store_structure(default_state_store())

    if isinstance(data, dict) and isinstance(data.get("symbol_states"), dict):
        store = default_state_store()
        store.update({k: v for k, v in data.items() if k != "symbol_states"})
        store["symbol_states"] = data.get("symbol_states", {})
        return upgrade_state_store_structure(store)

    # Backward-compatible migration from legacy single-symbol state.
    legacy_store = {
        "version": "v4_multi_symbol_pools",
        "symbol_states": {
            SYMBOL: data if isinstance(data, dict) else default_state(),
        },
    }
    return upgrade_state_store_structure(legacy_store)


def state_for_symbol_from_store(store: Dict[str, Any], symbol: str) -> Dict[str, Any]:
    store = upgrade_state_store_structure(store)
    spec = symbol_spec_for_symbol(symbol)
    state = upgrade_symbol_state_structure(
        dict(store.get("symbol_states", {}).get(symbol, {}) or {}),
        spec=spec,
    )
    if state.get("open_position"):
        state["open_position"] = normalize_open_position(dict(state["open_position"]))
    return state


def load_state() -> Dict[str, Any]:
    spec = active_symbol_spec()
    store = load_state_store()
    return state_for_symbol_from_store(store, str(spec["symbol"]))


def save_state(state: Dict[str, Any]) -> None:
    spec = active_symbol_spec()
    store = upgrade_state_store_structure(load_state_store())
    store.setdefault("symbol_states", {})
    store["version"] = "v4_multi_symbol_pools"
    store["symbol_states"][str(spec["symbol"])] = upgrade_symbol_state_structure(
        dict(state or {}),
        spec=spec,
    )
    with open(STATE_FILE, "w", encoding="utf-8") as f:
        json.dump(store, f, ensure_ascii=False, indent=2)

# ------------------------
# Position management
# ------------------------


def calc_qty(balance: float, entry: float, stop: float, risk_budget_multiplier: float = 1.0) -> float:
    risk_amount = max(balance * risk_config()["risk_per_trade"] * float(risk_budget_multiplier), 1.0)
    stop_distance = abs(entry - stop)
    if stop_distance <= 0:
        return 0.0
    return risk_amount / stop_distance


def realize_position_leg(
    state: Dict[str, Any],
    pos: Dict[str, Any],
    exit_price: float,
    qty: float,
    now_ts: pd.Timestamp,
) -> Dict[str, float]:
    gross_pnl, cost, net_pnl = leg_pnl_components(
        pos["side"],
        float(pos["entry_price"]),
        float(exit_price),
        float(qty),
    )
    pos["remaining_qty"] = max(0.0, float(pos.get("remaining_qty", pos["qty"])) - float(qty))
    pos["realized_gross_pnl"] = float(pos.get("realized_gross_pnl", 0.0)) + gross_pnl
    pos["realized_costs"] = float(pos.get("realized_costs", 0.0)) + cost
    pos["realized_net_pnl"] = float(pos.get("realized_net_pnl", 0.0)) + net_pnl
    state["balance"] = float(state.get("balance", START_BALANCE)) + net_pnl
    state["peak_balance"] = max(float(state.get("peak_balance", START_BALANCE)), float(state["balance"]))
    ensure_daily_risk_bucket(state, now_ts)
    state["daily_realized_pnl"] = float(state.get("daily_realized_pnl", 0.0)) + net_pnl
    evaluate_pause_rules(state, now_ts)
    return {
        "gross_pnl": gross_pnl,
        "fees_slippage": cost,
        "net_pnl": net_pnl,
    }


def favorable_move_r(pos: Dict[str, Any], row: pd.Series) -> float:
    risk_r = float(pos.get("risk_R", 0.0) or 0.0)
    if risk_r <= 0:
        return 0.0
    best_price = favorable_price_on_bar(pos["side"], row)
    move = side_price_move(pos["side"], float(pos["entry_price"]), best_price)
    return max(0.0, move / risk_r)


def classify_early_failure_bucket(
    hold_hours: Any,
    net_pnl: Any,
    exit_reason: Any,
) -> str:
    hold_value = pd.to_numeric(pd.Series([hold_hours]), errors="coerce").iloc[0]
    pnl_value = pd.to_numeric(pd.Series([net_pnl]), errors="coerce").iloc[0]
    exit_text = str(exit_reason or "").strip().lower()
    failed = (not pd.isna(pnl_value) and pnl_value <= 0) or ("stop" in exit_text)
    if pd.isna(hold_value) or not failed:
        return "no_early_failure"
    if hold_value <= 3:
        return "1-3h"
    if hold_value <= 6:
        return "4-6h"
    if hold_value <= 12:
        return "7-12h"
    return "no_early_failure"


def update_position_management(
    state: Dict[str, Any],
    pos: Dict[str, Any],
    row: pd.Series,
    management_events: Optional[List[str]] = None,
) -> None:
    pos["management_flags"] = {
        **default_management_flags(),
        **dict(pos.get("management_flags", {})),
    }
    management = position_management_config()
    entry_price = float(pos["entry_price"])
    risk_r = float(pos.get("risk_R", 0.0) or 0.0)
    current_stop = float(pos.get("current_stop_price", pos["initial_stop_price"]))
    favorable_r = favorable_move_r(pos, row)
    be_trigger = float(management["breakeven_trigger_r"])

    if risk_r > 0 and favorable_r >= be_trigger and not pos["management_flags"]["breakeven_triggered"]:
        be_offset = float(management["breakeven_offset_r"]) * risk_r
        breakeven_stop = entry_price + be_offset if side_is_long(pos["side"]) else entry_price - be_offset
        if update_position_stop(state, pos, row, breakeven_stop, "moved stop to breakeven", management_events):
            pos["management_flags"]["breakeven_triggered"] = True

    can_use_sar = (
        bool(management["enable_sar_trailing"])
        and not pd.isna(row.get("sar"))
        and (
            not management["sar_trailing_only_after_partial"]
            or pos["management_flags"]["partial_take_profit_triggered"]
        )
    )
    if can_use_sar:
        atr_value = float(row["atr"]) if not pd.isna(row["atr"]) else 0.0
        sar_buffer = atr_value * float(management["sar_buffer_atr"])
        if side_is_long(pos["side"]) and float(row["close"]) > float(row["sar"]):
            proposed_stop = float(row["sar"]) - sar_buffer
        elif not side_is_long(pos["side"]) and float(row["close"]) < float(row["sar"]):
            proposed_stop = float(row["sar"]) + sar_buffer
        else:
            proposed_stop = current_stop

        if update_position_stop(state, pos, row, proposed_stop, "trailing protection activated", management_events):
            pos["management_flags"]["trailing_triggered"] = True
            pos["management_flags"]["sar_protection_active"] = True


def finalize_trade_record(
    state: Dict[str, Any],
    pos: Dict[str, Any],
    row: pd.Series,
    exit_price: float,
    exit_reason: str,
    remaining_qty: float,
) -> Dict[str, Any]:
    now_ts = pd.Timestamp(row["time"])
    entry_ts = pd.Timestamp(pos["entry_time"], tz="UTC")
    final_leg = realize_position_leg(state, pos, exit_price, remaining_qty, now_ts)
    total_net_pnl = float(pos.get("realized_net_pnl", 0.0))
    total_gross_pnl = float(pos.get("realized_gross_pnl", 0.0))
    total_cost = float(pos.get("realized_costs", 0.0))
    hold_hours = float((now_ts - entry_ts) / pd.Timedelta(hours=1))

    if total_net_pnl < 0:
        state["consecutive_losses"] = int(state.get("consecutive_losses", 0)) + 1
    else:
        state["consecutive_losses"] = 0
    evaluate_pause_rules(state, now_ts)
    early_failure_bucket = classify_early_failure_bucket(hold_hours, total_net_pnl, exit_reason)

    trade = {
        "trade_id": int(pos["trade_id"]),
        "symbol": pos["symbol"],
        "timeframe": pos["timeframe"],
        "strategy_type": pos.get("strategy_type"),
        "entry_time": pos["entry_time"],
        "exit_time": to_iso(now_ts),
        "side": pos["side"],
        "entry_price": float(pos["entry_price"]),
        "exit_price": float(exit_price),
        "stop_price": float(pos.get("current_stop_price", pos["initial_stop_price"])),
        "take_price": float(pos.get("take_profit_2", pos.get("take_price", exit_price))),
        "initial_stop_price": float(pos["initial_stop_price"]),
        "current_stop_price": float(pos.get("current_stop_price", pos["initial_stop_price"])),
        "take_profit_1": float(pos["take_profit_1"]),
        "take_profit_2": float(pos["take_profit_2"]),
        "risk_R": float(pos["risk_R"]),
        "qty": float(pos["qty"]),
        "remaining_qty_at_exit": float(pos.get("remaining_qty", 0.0)),
        "gross_pnl": total_gross_pnl,
        "fees_slippage": total_cost,
        "net_pnl": total_net_pnl,
        "hold_hours": hold_hours,
        "exit_reason": exit_reason,
        "entry_signal_score": int(pos["signal_score"]),
        "market_state_at_entry": pos["market_state_at_entry"],
        "sar_at_entry": pos.get("sar_at_entry"),
        "atr_at_entry": pos.get("atr_at_entry"),
        "atr_pct_at_entry": pos.get("atr_pct_at_entry"),
        "atr_regime_label": pos.get("atr_regime_label"),
        "bar_range_atr_at_entry": pos.get("bar_range_atr_at_entry"),
        "two_bar_range_atr_at_entry": pos.get("two_bar_range_atr_at_entry"),
        "atr_risk_budget_multiplier": pos.get("atr_risk_budget_multiplier"),
        "adx_at_entry": pos.get("adx_at_entry"),
        "rsi_at_entry": pos.get("rsi_at_entry"),
        "ema20_at_entry": pos.get("ema20_at_entry"),
        "ema50_at_entry": pos.get("ema50_at_entry"),
        "ema200_at_entry": pos.get("ema200_at_entry"),
        "signal_breakdown": json_text(pos.get("signal_breakdown", {})),
        "entry_reasons": "|".join(pos.get("entry_reasons", [])),
        "reject_reason": pos.get("reject_reason", ""),
        "reject_reasons": "|".join(pos.get("reject_reasons", [])),
        "breakout_quality_score": int(pos.get("breakout_quality_score", 0) or 0),
        "continuation_quality_score": int(pos.get("continuation_quality_score", 0) or 0),
        "entry_quality_label": pos.get("entry_quality_label"),
        "early_failure_bucket": early_failure_bucket,
        "management_flags": json_text(pos.get("management_flags", {})),
        "management_event_log": " || ".join(pos.get("management_event_log", [])),
        "current_stop_updates_count": int(pos.get("current_stop_updates_count", 0)),
        "breakeven_triggered": bool(pos.get("management_flags", {}).get("breakeven_triggered", False)),
        "partial_tp_triggered": bool(pos.get("management_flags", {}).get("partial_take_profit_triggered", False)),
        "trailing_triggered": bool(pos.get("management_flags", {}).get("trailing_triggered", False)),
        "tp_stage_reached": int(pos.get("tp_stage_reached", 0)),
    }

    state["open_position"] = None
    _ = final_leg
    return trade


def open_position(
    state: Dict[str, Any],
    row: pd.Series,
    signal: Dict[str, Any],
    gate: Dict[str, Any],
    management_events: Optional[List[str]] = None,
) -> Optional[Dict[str, Any]]:
    if not gate["allow"]:
        return None

    spec = active_symbol_spec()
    management = position_management_config()
    price = float(row["close"])
    atr_value = float(row["atr"])
    atr_pct_value = float(row["atr_pct"]) if not pd.isna(row["atr_pct"]) else np.nan
    atr_regime_label = classify_atr_regime_label(atr_pct_value)
    atr_risk_budget_multiplier = atr_risk_budget_multiplier_for_regime(atr_regime_label)
    side = signal["direction"]
    if pd.isna(atr_value) or atr_value <= 0:
        return None

    if side == "LONG":
        stop_price = price - risk_config()["stop_atr_mult"] * atr_value
        take_profit_1 = price + float(management["tp1_atr_mult"]) * atr_value
        take_profit_2 = price + float(management["tp2_atr_mult"]) * atr_value
    else:
        stop_price = price + risk_config()["stop_atr_mult"] * atr_value
        take_profit_1 = price - float(management["tp1_atr_mult"]) * atr_value
        take_profit_2 = price - float(management["tp2_atr_mult"]) * atr_value

    qty = calc_qty(float(state["balance"]), price, stop_price, risk_budget_multiplier=atr_risk_budget_multiplier)
    if qty <= 0:
        return None

    tp1_qty = qty * float(management["tp1_qty_fraction"])
    tp2_qty = max(0.0, qty - tp1_qty)
    risk_r = abs(price - stop_price)

    pos = {
        "trade_id": int(state["trade_id_seq"]),
        "symbol": spec["symbol"],
        "timeframe": spec["timeframe"],
        "strategy_type": gate.get("strategy_type"),
        "side": side,
        "entry_time": to_iso(pd.Timestamp(row["time"])),
        "entry_price": price,
        "initial_stop_price": stop_price,
        "current_stop_price": stop_price,
        "stop_price": stop_price,
        "take_profit_1": take_profit_1,
        "take_profit_2": take_profit_2,
        "take_price": take_profit_2,
        "risk_R": risk_r,
        "qty": qty,
        "remaining_qty": qty,
        "tp1_qty": tp1_qty,
        "tp2_qty": tp2_qty,
        "realized_gross_pnl": 0.0,
        "realized_costs": 0.0,
        "realized_net_pnl": 0.0,
        "signal_score": int(signal["score"]),
        "signal_breakdown": dict(signal.get("selected_breakdown", {})),
        "market_state": row["state"],
        "market_state_at_entry": row["state"],
        "reject_reason": "",
        "reject_reasons": [],
        "breakout_quality_score": int(signal.get("selected_breakout_quality_score", 0) or 0),
        "continuation_quality_score": int(signal.get("selected_continuation_quality_score", 0) or 0),
        "entry_quality_label": signal.get("selected_entry_quality_label"),
        "atr_at_entry": atr_value,
        "atr_pct_at_entry": atr_pct_value,
        "atr_regime_label": atr_regime_label,
        "bar_range_atr_at_entry": float(row["bar_range_atr"]) if not pd.isna(row["bar_range_atr"]) else np.nan,
        "two_bar_range_atr_at_entry": float(row["two_bar_range_atr"]) if not pd.isna(row["two_bar_range_atr"]) else np.nan,
        "atr_risk_budget_multiplier": atr_risk_budget_multiplier,
        "adx_at_entry": float(row["adx"]) if not pd.isna(row["adx"]) else np.nan,
        "rsi_at_entry": float(row["rsi"]) if not pd.isna(row["rsi"]) else np.nan,
        "ema20_at_entry": float(row["ema20"]) if not pd.isna(row["ema20"]) else np.nan,
        "ema50_at_entry": float(row["ema50"]) if not pd.isna(row["ema50"]) else np.nan,
        "ema200_at_entry": float(row["ema200"]) if not pd.isna(row["ema200"]) else np.nan,
        "sar_at_entry": float(row["sar"]) if not pd.isna(row["sar"]) else np.nan,
        "entry_reasons": list(signal["reasons"]),
        "management_flags": default_management_flags(),
        "management_event_log": [],
        "current_stop_updates_count": 0,
        "tp_stage_reached": 0,
    }
    state["trade_id_seq"] += 1
    state["open_position"] = pos
    append_management_event(state, pos, row, f"opened {side} strategy={gate.get('strategy_type')}", management_events)
    return pos


def maybe_close_position(
    state: Dict[str, Any],
    row: pd.Series,
    management_events: Optional[List[str]] = None,
) -> Optional[Dict[str, Any]]:
    pos = state.get("open_position")
    if not pos:
        return None
    pos = normalize_open_position(pos)
    state["open_position"] = pos

    side = pos["side"]
    entry_price = float(pos["entry_price"])
    qty = float(pos["remaining_qty"])
    stop_price = float(pos["current_stop_price"])
    tp1_price = float(pos["take_profit_1"])
    tp2_price = float(pos["take_profit_2"])

    high = float(row["high"])
    low = float(row["low"])
    close = float(row["close"])
    now_ts = pd.Timestamp(row["time"])
    entry_ts = pd.Timestamp(pos["entry_time"], tz="UTC")

    exit_reason = None
    exit_price = None

    if side == "LONG":
        if low <= stop_price and high >= tp2_price:
            exit_reason = "stop_and_take_same_bar_conservative_stop"
            exit_price = stop_price
        elif low <= stop_price:
            if pos.get("management_flags", {}).get("partial_take_profit_triggered"):
                exit_reason = "stop_loss_after_tp1"
            elif stop_price >= float(pos["entry_price"]):
                exit_reason = "breakeven_stop"
            else:
                exit_reason = "stop_loss"
            exit_price = stop_price
    else:
        if high >= stop_price and low <= tp2_price:
            exit_reason = "stop_and_take_same_bar_conservative_stop"
            exit_price = stop_price
        elif high >= stop_price:
            if pos.get("management_flags", {}).get("partial_take_profit_triggered"):
                exit_reason = "stop_loss_after_tp1"
            elif stop_price <= float(pos["entry_price"]):
                exit_reason = "breakeven_stop"
            else:
                exit_reason = "stop_loss"
            exit_price = stop_price

    if exit_reason is not None:
        return finalize_trade_record(state, pos, row, float(exit_price), exit_reason, qty)

    tp1_hit = (high >= tp1_price) if side_is_long(side) else (low <= tp1_price)
    if (
        tp1_hit
        and not pos["management_flags"]["partial_take_profit_triggered"]
        and float(pos.get("tp1_qty", 0.0)) > 0
    ):
        realize_position_leg(state, pos, tp1_price, float(pos["tp1_qty"]), now_ts)
        pos["management_flags"]["partial_take_profit_triggered"] = True
        pos["tp_stage_reached"] = max(int(pos.get("tp_stage_reached", 0)), 1)
        append_management_event(state, pos, row, f"tp1 reached at {fmt_num(tp1_price)}", management_events)
        if update_position_stop(state, pos, row, float(pos["entry_price"]), "moved stop to breakeven", management_events):
            pos["management_flags"]["breakeven_triggered"] = True

    qty = float(pos["remaining_qty"])
    if qty <= 0:
        state["open_position"] = pos
        return None

    tp2_hit = (high >= tp2_price) if side_is_long(side) else (low <= tp2_price)
    if tp2_hit:
        pos["tp_stage_reached"] = max(int(pos.get("tp_stage_reached", 0)), 2)
        append_management_event(state, pos, row, f"tp2 reached at {fmt_num(tp2_price)}", management_events)
        return finalize_trade_record(state, pos, row, tp2_price, "take_profit_2", qty)

    update_position_management(state, pos, row, management_events=management_events)

    hold_hours = (now_ts - entry_ts) / pd.Timedelta(hours=1)
    if exit_reason is None and hold_hours >= position_management_config()["max_hold_hours"]:
        exit_reason = "time_exit"
        exit_price = close

    if exit_reason is None:
        state["open_position"] = pos
        return None
    return finalize_trade_record(state, pos, row, float(exit_price), exit_reason, float(pos["remaining_qty"]))


def pending_candle_indexes(df: pd.DataFrame, last_processed_time: Optional[str]) -> List[int]:
    if df.empty:
        return []

    # Keep first-run behavior intact: without an anchor we only process the latest closed candle.
    if not last_processed_time:
        return [len(df) - 1]

    try:
        last_ts = pd.Timestamp(last_processed_time, tz="UTC")
    except Exception:
        return [len(df) - 1]

    pending: List[int] = []
    for i in range(1, len(df)):
        row_ts = pd.Timestamp(df.iloc[i]["time"])
        if row_ts > last_ts:
            pending.append(i)
    return pending


def build_bar_processing_meta(
    state: Dict[str, Any],
    row: pd.Series,
    signal: Dict[str, Any],
    gate: Dict[str, Any],
    *,
    position_before_processing: bool,
    open_position_before_signal: bool,
    position_after_processing: bool,
    trade_executed: bool,
    closed_trade: Optional[Dict[str, Any]],
    processing_mode: str,
    initial_last_processed_time: Optional[str],
    management_events: Optional[List[str]] = None,
    already_processed: bool = False,
) -> Dict[str, Any]:
    row_time = to_iso(pd.Timestamp(row["time"]))
    signal_generated = signal.get("direction") is not None
    trade_plan_preview = build_trade_plan_preview(state, row, signal, gate)
    position_opened_this_bar = False
    pos = state.get("open_position")
    if pos:
        entry_ts = parse_utc_timestamp(pos.get("entry_time"))
        row_ts = parse_utc_timestamp(row_time)
        position_opened_this_bar = bool(entry_ts is not None and row_ts is not None and entry_ts == row_ts)

    position_source = "none"
    if pos:
        if position_opened_this_bar:
            position_source = "catchup" if processing_mode == "catchup" else "signal"
        else:
            entry_ts = parse_utc_timestamp(pos.get("entry_time"))
            anchor_ts = parse_utc_timestamp(initial_last_processed_time)
            row_ts = parse_utc_timestamp(row_time)
            if (
                processing_mode == "catchup"
                and entry_ts is not None
                and row_ts is not None
                and entry_ts <= row_ts
                and (anchor_ts is None or entry_ts > anchor_ts)
            ):
                position_source = "catchup"
            else:
                position_source = "carry"

    if already_processed:
        if position_opened_this_bar:
            execution_reason = "already_processed_this_bar_prior_open"
        else:
            execution_reason = "already_processed_this_bar"
    elif trade_executed:
        execution_reason = "opened_from_signal_catchup" if processing_mode == "catchup" else "opened_from_signal"
    elif closed_trade is not None and position_after_processing:
        execution_reason = "closed_then_reopened"
    elif closed_trade is not None:
        if signal_generated and not gate["allow"]:
            primary_reason = gate.get("primary_block_reason") or (gate["reasons"][0] if gate["reasons"] else "gate_blocked")
            execution_reason = f"closed_then_blocked:{primary_reason}"
        else:
            execution_reason = "closed_position_no_new_open"
    elif position_before_processing and position_after_processing:
        execution_reason = "existing_position_carried"
    elif not signal_generated:
        execution_reason = "no_signal"
    elif not gate["allow"]:
        primary_reason = gate.get("primary_block_reason") or (gate["reasons"][0] if gate["reasons"] else "gate_blocked")
        execution_reason = f"blocked:{primary_reason}"
    else:
        execution_reason = "signal_not_executed"

    if processing_mode == "catchup" and not already_processed and not execution_reason.endswith("_catchup"):
        execution_reason = f"catchup:{execution_reason}"

    return {
        "signal_bar_time": row_time,
        "signal_direction_raw": signal.get("direction"),
        "signal_score_raw": int(signal.get("score", 0)),
        "strategy_type": gate.get("strategy_type") or row.get("strategy_type"),
        "signal_generated": bool(signal_generated),
        "trade_executed": bool(trade_executed),
        "executed_trade_this_bar": yes_no(bool(trade_executed)),
        "execution_reason": execution_reason,
        "position_before_processing": bool(position_before_processing),
        "position_after_processing": bool(position_after_processing),
        "position_before_signal": bool(open_position_before_signal),
        "position_opened_this_bar": bool(position_opened_this_bar),
        "current_position_opened_this_bar": yes_no(bool(position_opened_this_bar)),
        "position_source": position_source,
        "current_position_source": position_source,
        "processing_mode": processing_mode,
        "closed_trade_this_bar": bool(closed_trade is not None),
        "management_events_this_bar": list(management_events or []),
        "management_event_count_this_bar": int(len(management_events or [])),
        "latest_management_event": (management_events[-1] if management_events else state.get("last_management_event")),
        "trade_plan_preview": trade_plan_preview,
    }


def process_candle(
    state: Dict[str, Any],
    df: pd.DataFrame,
    i: int,
    trades_log_path: Optional[str] = TRADES_LOG,
    processing_mode: str = "normal",
    initial_last_processed_time: Optional[str] = None,
) -> Dict[str, Any]:
    row = df.iloc[i]
    row_time = to_iso(pd.Timestamp(row["time"]))
    position_before_processing = bool(state.get("open_position") is not None)
    management_events: List[str] = []

    closed_trade = maybe_close_position(state, row, management_events=management_events)
    if closed_trade is not None and trades_log_path:
        append_row(trades_log_path, closed_trade)

    open_position_before_signal = bool(state.get("open_position") is not None)
    signal = signal_detail(df, i)
    gate = trade_gate(row, state, signal)
    state["market_state_block"] = bool(gate.get("market_state_block", False))
    opened = None

    if state.get("last_processed_time") != row_time:
        opened = open_position(state, row, signal, gate, management_events=management_events)
        if opened:
            gate = trade_gate(row, state, signal)
        state["last_processed_time"] = row_time

    open_position_after_signal = bool(state.get("open_position") is not None)
    bar_meta = build_bar_processing_meta(
        state,
        row,
        signal,
        gate,
        position_before_processing=position_before_processing,
        open_position_before_signal=open_position_before_signal,
        position_after_processing=open_position_after_signal,
        trade_executed=bool(opened),
        closed_trade=closed_trade,
        processing_mode=processing_mode,
        initial_last_processed_time=initial_last_processed_time,
        management_events=management_events,
    )
    return {
        "row": row,
        "signal": signal,
        "gate": gate,
        "closed_trade": closed_trade,
        "bar_meta": bar_meta,
        "open_position_before_signal": open_position_before_signal,
        "open_position_after_signal": open_position_after_signal,
    }


def current_equity(state: Dict[str, Any], row: pd.Series) -> Tuple[float, float]:
    balance = float(state["balance"])
    pos = state.get("open_position")
    if not pos:
        return balance, 0.0
    pos = normalize_open_position(dict(pos))
    state["open_position"] = pos

    entry = float(pos["entry_price"])
    qty = float(pos.get("remaining_qty", pos["qty"]))
    price = float(row["close"])
    unrealized = side_price_move(pos["side"], entry, price) * qty
    equity = balance + unrealized
    return equity, unrealized


def should_audit_long_trend_chase_candidate(signal: Dict[str, Any], gate: Dict[str, Any]) -> bool:
    if signal.get("direction") != "LONG":
        return False
    if not gate.get("long_trend_chase_filter_triggered"):
        return False

    remaining_reasons = [reason for reason in gate.get("reasons", []) if reason != "long_trend_chase_block"]
    return len(remaining_reasons) == 0


def simulate_hypothetical_signal_trade(
    df: pd.DataFrame,
    entry_index: int,
    signal: Dict[str, Any],
    audit_block_reason: str,
) -> Optional[Dict[str, Any]]:
    state = default_state()
    row = df.iloc[entry_index]
    opened = open_position(state, row, signal, {"allow": True})
    if not opened:
        return None

    trade = None
    for j in range(entry_index + 1, len(df)):
        trade = maybe_close_position(state, df.iloc[j])
        if trade is not None:
            break

    if trade is None:
        pos = state.get("open_position")
        if not pos:
            return None

        exit_row = df.iloc[-1]
        entry_price = float(pos["entry_price"])
        exit_price = float(exit_row["close"])
        qty = float(pos["qty"])
        entry_ts = pd.Timestamp(pos["entry_time"], tz="UTC")
        exit_ts = pd.Timestamp(exit_row["time"])
        if exit_ts.tzinfo is None:
            exit_ts = exit_ts.tz_localize("UTC")
        else:
            exit_ts = exit_ts.tz_convert("UTC")
        gross_pnl, cost, net_pnl = leg_pnl_components(pos["side"], entry_price, exit_price, qty)
        hold_hours = float((exit_ts - entry_ts) / pd.Timedelta(hours=1))

        trade = {
            "trade_id": int(pos["trade_id"]),
            "symbol": pos["symbol"],
            "timeframe": pos["timeframe"],
            "strategy_type": pos.get("strategy_type"),
            "entry_time": pos["entry_time"],
            "exit_time": to_iso(exit_ts),
            "side": pos["side"],
            "entry_price": entry_price,
            "exit_price": exit_price,
            "stop_price": float(pos["current_stop_price"]),
            "take_price": float(pos["take_profit_2"]),
            "initial_stop_price": float(pos["initial_stop_price"]),
            "current_stop_price": float(pos["current_stop_price"]),
            "take_profit_1": float(pos["take_profit_1"]),
            "take_profit_2": float(pos["take_profit_2"]),
            "risk_R": float(pos["risk_R"]),
            "qty": qty,
            "remaining_qty_at_exit": qty,
            "gross_pnl": gross_pnl,
            "fees_slippage": cost,
            "net_pnl": net_pnl,
            "hold_hours": hold_hours,
            "exit_reason": "open_until_end",
            "entry_signal_score": pos["signal_score"],
            "market_state_at_entry": pos["market_state_at_entry"],
            "sar_at_entry": pos.get("sar_at_entry"),
            "atr_at_entry": pos.get("atr_at_entry"),
            "adx_at_entry": pos.get("adx_at_entry"),
            "rsi_at_entry": pos.get("rsi_at_entry"),
            "ema20_at_entry": pos.get("ema20_at_entry"),
            "ema50_at_entry": pos.get("ema50_at_entry"),
            "ema200_at_entry": pos.get("ema200_at_entry"),
            "signal_breakdown": json_text(pos.get("signal_breakdown", {})),
            "entry_reasons": "|".join(pos.get("entry_reasons", [])),
            "reject_reason": pos.get("reject_reason", ""),
            "reject_reasons": "|".join(pos.get("reject_reasons", [])),
            "breakout_quality_score": int(pos.get("breakout_quality_score", 0) or 0),
            "continuation_quality_score": int(pos.get("continuation_quality_score", 0) or 0),
            "entry_quality_label": pos.get("entry_quality_label"),
            "early_failure_bucket": classify_early_failure_bucket(hold_hours, net_pnl, "open_until_end"),
            "management_flags": json_text(pos.get("management_flags", {})),
            "management_event_log": " || ".join(pos.get("management_event_log", [])),
            "current_stop_updates_count": int(pos.get("current_stop_updates_count", 0)),
            "breakeven_triggered": bool(pos.get("management_flags", {}).get("breakeven_triggered", False)),
            "partial_tp_triggered": bool(pos.get("management_flags", {}).get("partial_take_profit_triggered", False)),
            "trailing_triggered": bool(pos.get("management_flags", {}).get("trailing_triggered", False)),
            "tp_stage_reached": int(pos.get("tp_stage_reached", 0)),
        }

    trade["audit_block_reason"] = audit_block_reason
    return trade

# ------------------------
# Reporting
# ------------------------


def profit_factor_from_pnl(pnl: pd.Series) -> Optional[float]:
    clean = pd.to_numeric(pnl, errors="coerce").dropna()
    if len(clean) == 0:
        return None
    gross_profit = float(clean[clean > 0].sum())
    gross_loss = float(-clean[clean < 0].sum())
    if gross_loss <= 0:
        return None
    return gross_profit / gross_loss


def side_metrics_from_group(group: pd.DataFrame) -> Dict[str, Optional[float]]:
    if group.empty or "net_pnl" not in group.columns:
        return {
            "trade_count": 0,
            "win_rate": None,
            "net_pnl": 0.0,
            "profit_factor": None,
            "avg_hold_hours": None,
            "early_failure_rate": 0.0,
        }

    pnl = pd.to_numeric(group["net_pnl"], errors="coerce").dropna()
    hold_hours = pd.to_numeric(group.get("hold_hours"), errors="coerce").dropna()
    early_failure_bucket = group.get("early_failure_bucket", pd.Series(index=group.index, dtype=object)).fillna("no_early_failure").astype(str)
    early_failure_rate = float((early_failure_bucket != "no_early_failure").mean() * 100.0) if len(group) else 0.0
    return {
        "trade_count": int(len(group)),
        "win_rate": float((pnl > 0).mean() * 100.0) if len(pnl) else None,
        "net_pnl": float(pnl.sum()) if len(pnl) else 0.0,
        "profit_factor": profit_factor_from_pnl(pnl),
        "avg_hold_hours": float(hold_hours.mean()) if len(hold_hours) else None,
        "early_failure_rate": early_failure_rate,
    }


def summarize_side_level_stats(trades_df: pd.DataFrame) -> Dict[str, Optional[float]]:
    work = prepare_trade_analysis(trades_df)
    summary: Dict[str, Optional[float]] = {}
    for side in ["LONG", "SHORT"]:
        metrics = side_metrics_from_group(work[work.get("side", pd.Series(dtype=object)).astype(str) == side].copy())
        prefix = side.lower()
        summary[f"{prefix}_trade_count"] = metrics["trade_count"]
        summary[f"{prefix}_win_rate"] = metrics["win_rate"]
        summary[f"{prefix}_net_pnl"] = metrics["net_pnl"]
        summary[f"{prefix}_profit_factor"] = metrics["profit_factor"]
        summary[f"{prefix}_avg_hold_hours"] = metrics["avg_hold_hours"]
        summary[f"{prefix}_early_failure_rate"] = metrics["early_failure_rate"]
    return summary


def compute_stats_from_data(trades_df: pd.DataFrame, equity_df: pd.DataFrame) -> Dict[str, Any]:
    stats: Dict[str, Any] = {
        "total_trades": 0,
        "wins": 0,
        "losses": 0,
        "win_rate": None,
        "net_pnl": 0.0,
        "avg_trade": None,
        "avg_hold_hours": None,
        "profit_factor": None,
        "max_consec_losses": 0,
        "max_drawdown_pct": None,
        "last_7d_trades": 0,
    }

    if not trades_df.empty and "net_pnl" in trades_df.columns:
        pnl = trades_df["net_pnl"].astype(float)
        stats["total_trades"] = int(len(pnl))
        stats["wins"] = int((pnl > 0).sum())
        stats["losses"] = int((pnl < 0).sum())
        stats["win_rate"] = float((pnl > 0).mean() * 100) if len(pnl) else None
        stats["net_pnl"] = float(pnl.sum())
        stats["avg_trade"] = float(pnl.mean()) if len(pnl) else None
        gross_profit = float(pnl[pnl > 0].sum())
        gross_loss = float(-pnl[pnl < 0].sum())
        if gross_loss > 0:
            stats["profit_factor"] = gross_profit / gross_loss

        streak = 0
        max_streak = 0
        for value in pnl:
            if value < 0:
                streak += 1
                max_streak = max(max_streak, streak)
            else:
                streak = 0
        stats["max_consec_losses"] = int(max_streak)

        if "exit_time" in trades_df.columns:
            exit_ts = pd.to_datetime(trades_df["exit_time"], utc=True, errors="coerce")
            cutoff = pd.Timestamp.now(tz="UTC") - pd.Timedelta(days=7)
            stats["last_7d_trades"] = int((exit_ts >= cutoff).sum())

        if "hold_hours" in trades_df.columns:
            hold_hours = pd.to_numeric(trades_df["hold_hours"], errors="coerce").dropna()
            stats["avg_hold_hours"] = float(hold_hours.mean()) if len(hold_hours) else None

    if not equity_df.empty:
        equity_work = equity_df.copy()
        if "symbol" in equity_work.columns and equity_work["symbol"].astype(str).nunique() > 1:
            if "time" in equity_work.columns and "equity" in equity_work.columns:
                equity_work["time"] = pd.to_datetime(equity_work["time"], utc=True, errors="coerce")
                equity_work["equity"] = pd.to_numeric(equity_work["equity"], errors="coerce")
                equity_work = equity_work.dropna(subset=["time", "equity"])
                if not equity_work.empty:
                    symbol_count_by_time = equity_work.groupby("time")["symbol"].nunique()
                    expected_symbol_count = max(int(symbol_count_by_time.max() or 0), 1)
                    full_coverage_times = symbol_count_by_time[symbol_count_by_time >= expected_symbol_count].index
                    equity_work = equity_work[equity_work["time"].isin(full_coverage_times)].copy()
                    equity_work = (
                        equity_work.groupby("time", as_index=False)["equity"]
                        .sum()
                        .sort_values("time")
                    )
            else:
                equity_work = pd.DataFrame()

        if not equity_work.empty and "drawdown_pct" in equity_work.columns and "symbol" not in equity_work.columns:
            drawdown_pct = pd.to_numeric(equity_work["drawdown_pct"], errors="coerce").dropna()
            if len(drawdown_pct) > 0:
                stats["max_drawdown_pct"] = float(drawdown_pct.max())
        elif not equity_work.empty and "equity" in equity_work.columns:
            eq = pd.to_numeric(equity_work["equity"], errors="coerce").dropna()
            if len(eq) > 0:
                roll_max = eq.cummax().replace(0, np.nan)
                drawdown_pct = ((roll_max - eq) / roll_max * 100.0).clip(lower=0.0)
                drawdown_pct = drawdown_pct.dropna()
                if len(drawdown_pct) > 0:
                    stats["max_drawdown_pct"] = float(drawdown_pct.max())

    stats.update(summarize_side_level_stats(trades_df))
    return stats


def compute_stats(
    trades_path: str = TRADES_LOG,
    equity_path: str = EQUITY_LOG,
) -> Dict[str, Any]:
    trades_df = read_csv_safe(trades_path)
    equity_df = read_csv_safe(equity_path)
    return compute_stats_from_data(trades_df, equity_df)


def compute_historical_backtest_stats() -> Dict[str, Any]:
    historical_trades_df = read_csv_safe(HISTORICAL_TRADES_LOG) if os.path.exists(HISTORICAL_TRADES_LOG) else pd.DataFrame()
    historical_equity_df = read_csv_safe(HISTORICAL_EQUITY_LOG) if os.path.exists(HISTORICAL_EQUITY_LOG) else pd.DataFrame()
    if historical_trades_df.empty and historical_equity_df.empty:
        return compute_stats_from_data(pd.DataFrame(), pd.DataFrame())
    return compute_stats_from_data(historical_trades_df, historical_equity_df)


def summarize_side_diagnostics(trades_df: pd.DataFrame) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty:
        return {}

    side_stats = summarize_side_level_stats(work)
    summary: Dict[str, Any] = {
        "side_stats": side_stats,
        "short_mixed_failure_rate": None,
        "short_trend_failure_rate": None,
        "short_low_adx_failure_rate": None,
        "short_high_adx_failure_rate": None,
        "long_effective_short_weak_conditions": [],
        "diagnosis_lines": [],
    }

    short_df = work[work["side"].astype(str) == "SHORT"].copy()
    long_df = work[work["side"].astype(str) == "LONG"].copy()

    def mean_failure_rate(group: pd.DataFrame) -> Optional[float]:
        if group.empty:
            return None
        return float(group["is_early_failure"].mean() * 100.0)

    summary["short_mixed_failure_rate"] = mean_failure_rate(short_df[short_df["market_state_at_entry"] == "mixed"])
    summary["short_trend_failure_rate"] = mean_failure_rate(short_df[short_df["market_state_at_entry"] == "trend"])
    summary["short_low_adx_failure_rate"] = mean_failure_rate(short_df[short_df["trend_strength_bucket"] == "low_adx"])
    summary["short_high_adx_failure_rate"] = mean_failure_rate(
        short_df[short_df["trend_strength_bucket"].isin(["medium_adx", "high_adx"])]
    )

    for field, label in [
        ("breakout_quality_score", "breakout_quality"),
        ("continuation_quality_score", "continuation_quality"),
        ("adx_at_entry", "adx_strength"),
    ]:
        if field not in work.columns:
            continue
        long_profit = pd.to_numeric(long_df[long_df["net_pnl"] > 0][field], errors="coerce").dropna()
        long_loss = pd.to_numeric(long_df[long_df["net_pnl"] <= 0][field], errors="coerce").dropna()
        short_profit = pd.to_numeric(short_df[short_df["net_pnl"] > 0][field], errors="coerce").dropna()
        short_loss = pd.to_numeric(short_df[short_df["net_pnl"] <= 0][field], errors="coerce").dropna()
        long_delta = float(long_profit.mean() - long_loss.mean()) if len(long_profit) and len(long_loss) else None
        short_delta = float(short_profit.mean() - short_loss.mean()) if len(short_profit) and len(short_loss) else None
        if long_delta is not None and short_delta is not None and long_delta > 0 and short_delta <= 0:
            summary["long_effective_short_weak_conditions"].append(label)

    if (
        side_stats.get("short_profit_factor") is not None
        and side_stats.get("long_profit_factor") is not None
        and float(side_stats["short_profit_factor"]) < float(side_stats["long_profit_factor"])
    ):
        summary["diagnosis_lines"].append("SHORT underperforms LONG on profit factor in the current sample.")
    if (
        summary["short_mixed_failure_rate"] is not None
        and summary["short_trend_failure_rate"] is not None
        and float(summary["short_mixed_failure_rate"]) > float(summary["short_trend_failure_rate"])
    ):
        summary["diagnosis_lines"].append("SHORT fails earlier in mixed state than in trend state.")
    if (
        summary["short_low_adx_failure_rate"] is not None
        and summary["short_high_adx_failure_rate"] is not None
        and float(summary["short_low_adx_failure_rate"]) > float(summary["short_high_adx_failure_rate"])
    ):
        summary["diagnosis_lines"].append("SHORT is more fragile in lower-ADX environments.")
    if summary["long_effective_short_weak_conditions"]:
        summary["diagnosis_lines"].append(
            "Conditions that look more effective on LONG than SHORT: "
            + ", ".join(summary["long_effective_short_weak_conditions"])
        )

    return summary


def summarize_reject_reasons(gate_records_df: pd.DataFrame) -> Dict[str, Any]:
    if gate_records_df is None or gate_records_df.empty or "reject_reason" not in gate_records_df.columns:
        return {}

    def ignored_reason(reason: str) -> bool:
        return (
            reason in {"", "position_already_open", "balance_depleted"}
            or str(reason).startswith("paused_until_")
        )

    work = gate_records_df.copy()
    work["reject_reason"] = work["reject_reason"].fillna("").astype(str)
    work = work[work["reject_reason"] != ""].copy()
    work = work[~work["reject_reason"].apply(ignored_reason)].copy()
    if work.empty:
        return {}

    primary_top_counts = work["reject_reason"].value_counts().head(10).to_dict()
    primary_by_state: Dict[str, Dict[str, int]] = {}
    if "market_state" in work.columns:
        for state_key, group in work.groupby("market_state"):
            primary_by_state[str(state_key)] = group["reject_reason"].value_counts().head(5).to_dict()

    full_top_counts: Dict[str, int] = {}
    full_by_state: Dict[str, Dict[str, int]] = {}
    exploded = work.copy()
    if "reject_reasons" in exploded.columns:
        exploded["reject_reasons"] = exploded["reject_reasons"].fillna("").astype(str)
    else:
        exploded["reject_reasons"] = exploded["reject_reason"]
    exploded["reject_reasons"] = exploded["reject_reasons"].apply(lambda value: str(value).split("|"))
    exploded = exploded.explode("reject_reasons")
    exploded["reject_reasons"] = exploded["reject_reasons"].fillna("").astype(str).str.strip()
    exploded = exploded[exploded["reject_reasons"] != ""].copy()
    exploded = exploded[~exploded["reject_reasons"].apply(ignored_reason)].copy()
    if not exploded.empty:
        full_top_counts = exploded["reject_reasons"].value_counts().head(15).to_dict()
        if "market_state" in exploded.columns:
            for state_key, group in exploded.groupby("market_state"):
                full_by_state[str(state_key)] = group["reject_reasons"].value_counts().head(8).to_dict()

    return {
        "top_counts": primary_top_counts,
        "by_state": primary_by_state,
        "primary_top_counts": primary_top_counts,
        "primary_by_state": primary_by_state,
        "full_top_counts": full_top_counts,
        "full_by_state": full_by_state,
    }


def summarize_trade_group(trades_df: pd.DataFrame, group_col: str) -> Dict[str, Dict[str, Optional[float]]]:
    if trades_df.empty or group_col not in trades_df.columns or "net_pnl" not in trades_df.columns:
        return {}

    work = trades_df.copy()
    work[group_col] = work[group_col].fillna("None").astype(str)
    work["net_pnl"] = pd.to_numeric(work["net_pnl"], errors="coerce")
    work = work.dropna(subset=["net_pnl"])
    if work.empty:
        return {}

    summary: Dict[str, Dict[str, Optional[float]]] = {}
    for key, group in work.groupby(group_col):
        pnl = group["net_pnl"]
        summary[str(key)] = {
            "count": int(len(group)),
            "win_rate": float((pnl > 0).mean() * 100) if len(group) else None,
            "net_pnl": float(pnl.sum()),
        }
    return summary


def format_summary_line(label: str, summary: Dict[str, Dict[str, Optional[float]]]) -> Optional[str]:
    if not summary:
        return None

    parts: List[str] = []
    for key in sorted(summary.keys()):
        item = summary[key]
        parts.append(
            f"{key}(n={item['count']}, win={fmt_num(item['win_rate'])}%, pnl={fmt_num(item['net_pnl'])})"
        )
    return f"{label}: " + " | ".join(parts)


def ensure_group_summary_keys(
    summary: Dict[str, Dict[str, Optional[float]]],
    expected_keys: List[str],
) -> Dict[str, Dict[str, Optional[float]]]:
    result = dict(summary)
    for key in expected_keys:
        if key not in result:
            result[key] = {"count": 0, "win_rate": None, "net_pnl": 0.0}
    return result


def prepare_trade_analysis(trades_df: pd.DataFrame) -> pd.DataFrame:
    if trades_df.empty:
        return pd.DataFrame()

    work = trades_df.copy()
    work["net_pnl"] = pd.to_numeric(work.get("net_pnl"), errors="coerce")
    work["entry_signal_score"] = pd.to_numeric(work.get("entry_signal_score"), errors="coerce")
    work["hold_hours"] = pd.to_numeric(work.get("hold_hours"), errors="coerce")
    work["adx_at_entry"] = pd.to_numeric(work.get("adx_at_entry"), errors="coerce")
    work["atr_at_entry"] = pd.to_numeric(work.get("atr_at_entry"), errors="coerce")
    work["atr_pct_at_entry"] = pd.to_numeric(work.get("atr_pct_at_entry"), errors="coerce")
    work["bar_range_atr_at_entry"] = pd.to_numeric(work.get("bar_range_atr_at_entry"), errors="coerce")
    work["two_bar_range_atr_at_entry"] = pd.to_numeric(work.get("two_bar_range_atr_at_entry"), errors="coerce")
    work["breakout_quality_score"] = pd.to_numeric(work.get("breakout_quality_score"), errors="coerce")
    work["continuation_quality_score"] = pd.to_numeric(work.get("continuation_quality_score"), errors="coerce")
    work = work.dropna(subset=["net_pnl"])
    if work.empty:
        return work

    work["score_bucket"] = "unknown"
    work["score_bucket"] = work["entry_signal_score"].apply(signal_score_bucket_label)
    work["score_noise_bucket"] = work["entry_signal_score"].apply(
        lambda value: signal_score_bucket_label(value, extended=True)
    )

    work["hold_bucket"] = "unknown"
    work.loc[work["hold_hours"] <= 6, "hold_bucket"] = "<=6h"
    work.loc[(work["hold_hours"] > 6) & (work["hold_hours"] <= 12), "hold_bucket"] = "7-12h"
    work.loc[(work["hold_hours"] > 12) & (work["hold_hours"] <= 24), "hold_bucket"] = "13-24h"
    work.loc[work["hold_hours"] > 24, "hold_bucket"] = "24h+"

    exit_series = work.get("exit_reason", pd.Series(index=work.index, dtype=object)).fillna("").astype(str)
    work["exit_bucket"] = "other"
    work.loc[exit_series.str.contains("stop", case=False), "exit_bucket"] = "stop_loss"
    work.loc[exit_series.str.contains("take", case=False), "exit_bucket"] = "take_profit"
    work.loc[exit_series.str.contains("reverse", case=False), "exit_bucket"] = "reverse"
    work.loc[exit_series.isin(["time_exit", "timeout"]), "exit_bucket"] = "time_exit"

    if "side" in work.columns:
        work["side"] = work["side"].fillna("None").astype(str)
    if "market_state_at_entry" in work.columns:
        work["market_state_at_entry"] = work["market_state_at_entry"].fillna("None").astype(str)
    if "strategy_type" in work.columns:
        work["strategy_type"] = work["strategy_type"].fillna("None").astype(str)
    if "entry_quality_label" in work.columns:
        work["entry_quality_label"] = work["entry_quality_label"].fillna("unknown").astype(str)
    if "atr_regime_label" in work.columns:
        work["atr_regime_label"] = work["atr_regime_label"].fillna("").astype(str)
    else:
        work["atr_regime_label"] = ""
    work.loc[work["atr_regime_label"] == "", "atr_regime_label"] = work.loc[
        work["atr_regime_label"] == "",
        "atr_pct_at_entry",
    ].apply(classify_atr_regime_label)
    if "reject_reason" in work.columns:
        work["reject_reason"] = work["reject_reason"].fillna("").astype(str)
    if "early_failure_bucket" not in work.columns:
        work["early_failure_bucket"] = work.apply(
            lambda row: classify_early_failure_bucket(row.get("hold_hours"), row.get("net_pnl"), row.get("exit_reason")),
            axis=1,
        )
    work["early_failure_bucket"] = work["early_failure_bucket"].fillna("no_early_failure").astype(str)
    work["is_early_failure"] = work["early_failure_bucket"].astype(str) != "no_early_failure"
    work["trend_strength_bucket"] = "unknown"
    work.loc[work["adx_at_entry"] < 18, "trend_strength_bucket"] = "low_adx"
    work.loc[(work["adx_at_entry"] >= 18) & (work["adx_at_entry"] < 25), "trend_strength_bucket"] = "medium_adx"
    work.loc[work["adx_at_entry"] >= 25, "trend_strength_bucket"] = "high_adx"
    return work


def summarize_trade_subset_stats(group: pd.DataFrame) -> Dict[str, Optional[float]]:
    if group.empty:
        return {
            "count": 0,
            "win_rate": None,
            "net_pnl": 0.0,
            "avg_pnl": None,
            "profit_factor": None,
            "early_failure_rate": None,
        }

    pnl = pd.to_numeric(group["net_pnl"], errors="coerce").dropna()
    if pnl.empty:
        return {
            "count": int(len(group)),
            "win_rate": None,
            "net_pnl": 0.0,
            "avg_pnl": None,
            "profit_factor": None,
            "early_failure_rate": None,
        }

    gross_win = float(pnl[pnl > 0].sum())
    gross_loss = abs(float(pnl[pnl < 0].sum()))
    if gross_loss == 0:
        profit_factor = float("inf") if gross_win > 0 else None
    else:
        profit_factor = gross_win / gross_loss

    return {
        "count": int(len(group)),
        "win_rate": float((pnl > 0).mean() * 100.0),
        "net_pnl": float(pnl.sum()),
        "avg_pnl": float(pnl.mean()),
        "profit_factor": profit_factor,
        "early_failure_rate": float(group["is_early_failure"].mean() * 100.0),
    }


def summarize_atr_regime_review(trades_df: pd.DataFrame) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "atr_regime_label" not in work.columns:
        return {}

    summary: Dict[str, Any] = {"regimes": {}}
    for regime in ["low", "normal", "high"]:
        group = work[work["atr_regime_label"].astype(str) == regime].copy()
        summary["regimes"][regime] = summarize_trade_subset_stats(group)

    return summary


def summarize_atr_early_failure_review(trades_df: pd.DataFrame) -> Dict[str, Any]:
    regime_summary = summarize_atr_regime_review(trades_df)
    if not regime_summary:
        return {}

    work = prepare_trade_analysis(trades_df)
    regimes = regime_summary.get("regimes", {})
    low_rate = regimes.get("low", {}).get("early_failure_rate")
    normal_rate = regimes.get("normal", {}).get("early_failure_rate")
    high_rate = regimes.get("high", {}).get("early_failure_rate")
    low_atr_short = work[
        (work.get("atr_regime_label", pd.Series(index=work.index, dtype=object)).astype(str) == "low")
        & (work.get("side", pd.Series(index=work.index, dtype=object)).astype(str) == "SHORT")
    ].copy() if not work.empty else pd.DataFrame()
    low_atr_long = work[
        (work.get("atr_regime_label", pd.Series(index=work.index, dtype=object)).astype(str) == "low")
        & (work.get("side", pd.Series(index=work.index, dtype=object)).astype(str) == "LONG")
    ].copy() if not work.empty else pd.DataFrame()

    takeaway = "ATR early-failure relationship is still unclear in the current sample."
    if high_rate is not None and normal_rate is not None and low_rate is not None:
        if float(high_rate) > float(normal_rate) and float(high_rate) > float(low_rate):
            takeaway = "High ATR entries fail earlier more often; ATR can help risk budgeting."
        elif float(low_rate) > float(high_rate) and float(low_rate) > float(normal_rate):
            takeaway = "Low ATR entries are currently the more fragile bucket."
        else:
            takeaway = "ATR regimes look closer together; ATR is useful more for sizing than hard filtering."

    low_atr_short_early = float(low_atr_short["is_early_failure"].mean() * 100.0) if len(low_atr_short) else None
    low_atr_long_early = float(low_atr_long["is_early_failure"].mean() * 100.0) if len(low_atr_long) else None
    if (
        low_atr_short_early is not None
        and low_atr_long_early is not None
        and float(low_atr_short_early) > float(low_atr_long_early)
    ):
        takeaway += " Low-ATR SHORT setups look more fragile than low-ATR LONGs."

    return {
        "low_atr_early_failure_rate": low_rate,
        "normal_atr_early_failure_rate": normal_rate,
        "high_atr_early_failure_rate": high_rate,
        "low_atr_short_trade_count": int(len(low_atr_short)),
        "low_atr_short_net_pnl": float(pd.to_numeric(low_atr_short.get("net_pnl"), errors="coerce").sum()) if len(low_atr_short) else 0.0,
        "low_atr_short_early_failure_rate": low_atr_short_early,
        "low_atr_long_trade_count": int(len(low_atr_long)),
        "low_atr_long_net_pnl": float(pd.to_numeric(low_atr_long.get("net_pnl"), errors="coerce").sum()) if len(low_atr_long) else 0.0,
        "low_atr_long_early_failure_rate": low_atr_long_early,
        "simple_takeaway": takeaway,
    }


def summarize_atr_risk_leadership_review(trades_df: pd.DataFrame) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    regime_counts = {"low": 0, "normal": 0, "high": 0}
    if not work.empty and "atr_regime_label" in work.columns:
        atr_regime_series = work["atr_regime_label"].fillna("unknown").astype(str)
        for regime in regime_counts:
            regime_counts[regime] = int((atr_regime_series == regime).sum())

    posture_summary = (
        f"low->{atr_participation_posture_for_regime('low')} / {atr_management_posture_for_regime('low')} "
        f"({fmt_num(atr_risk_budget_multiplier_for_regime('low'))}x), "
        f"normal->{atr_participation_posture_for_regime('normal')} / {atr_management_posture_for_regime('normal')} "
        f"({fmt_num(atr_risk_budget_multiplier_for_regime('normal'))}x), "
        f"high->{atr_participation_posture_for_regime('high')} / {atr_management_posture_for_regime('high')} "
        f"({fmt_num(atr_risk_budget_multiplier_for_regime('high'))}x)"
    )

    takeaway = (
        "ATR now leads risk through sizing and posture: low ATR is trimmed cautiously, "
        "high ATR is scaled down defensively, and direction still belongs to the structure layer."
    )
    return {
        "current_atr_regime_distribution": regime_counts,
        "low_atr_risk_budget_multiplier": float(risk_config().get("low_atr_risk_budget_multiplier", 1.0)),
        "normal_atr_risk_budget_multiplier": float(risk_config().get("normal_atr_risk_budget_multiplier", 1.0)),
        "high_atr_risk_budget_multiplier": float(risk_config().get("high_atr_risk_budget_multiplier", 1.0)),
        "atr_participation_posture_summary": posture_summary,
        "atr_takeaway": takeaway,
    }


def signal_breakdown_lookup(df: pd.DataFrame) -> Dict[Tuple[str, str], Dict[str, int]]:
    lookup: Dict[Tuple[str, str], Dict[str, int]] = {}
    if df.empty:
        return lookup

    for i in range(1, len(df)):
        signal = signal_detail(df, i)
        entry_time = to_iso(pd.Timestamp(df.iloc[i]["time"]))
        lookup[(entry_time, "LONG")] = dict(signal.get("long_breakdown", empty_signal_breakdown()))
        lookup[(entry_time, "SHORT")] = dict(signal.get("short_breakdown", empty_signal_breakdown()))
    return lookup


def attach_trade_signal_breakdown(trades_df: pd.DataFrame, df: pd.DataFrame) -> pd.DataFrame:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "entry_time" not in work.columns or "side" not in work.columns:
        return pd.DataFrame()

    lookup = signal_breakdown_lookup(df)
    for component in SIGNAL_BREAKDOWN_COMPONENTS:
        work[component] = np.nan

    resolved = 0
    for idx, row in work.iterrows():
        entry_ts = pd.to_datetime(row.get("entry_time"), utc=True, errors="coerce")
        side = str(row.get("side", "")).strip().upper()
        if pd.isna(entry_ts) or side not in {"LONG", "SHORT"}:
            continue

        breakdown = lookup.get((to_iso(pd.Timestamp(entry_ts)), side))
        if breakdown is None:
            continue

        resolved += 1
        for component in SIGNAL_BREAKDOWN_COMPONENTS:
            work.at[idx, component] = float(breakdown.get(component, 0))

    work["breakdown_resolved"] = work[SIGNAL_BREAKDOWN_COMPONENTS].notna().all(axis=1)
    work["signal_component_sum"] = work[SIGNAL_BREAKDOWN_COMPONENTS].sum(axis=1, min_count=1)
    work["outcome_bucket"] = "flat"
    work.loc[work["net_pnl"] > 0, "outcome_bucket"] = "profit"
    work.loc[work["net_pnl"] < 0, "outcome_bucket"] = "loss"

    if resolved == 0:
        return pd.DataFrame()
    return work[work["breakdown_resolved"]].copy()


def summarize_signal_breakdown_means(group: pd.DataFrame) -> Dict[str, Optional[float]]:
    summary: Dict[str, Optional[float]] = {
        "count": int(len(group)),
        "avg_entry_signal_score": None,
        "score_std": None,
    }
    if group.empty:
        for component in SIGNAL_BREAKDOWN_COMPONENTS:
            summary[component] = None
        return summary

    score_series = pd.to_numeric(group.get("entry_signal_score"), errors="coerce").dropna()
    if len(score_series) > 0:
        summary["avg_entry_signal_score"] = float(score_series.mean())
        if len(score_series) > 1:
            summary["score_std"] = float(score_series.std(ddof=0))

    for component in SIGNAL_BREAKDOWN_COMPONENTS:
        component_series = pd.to_numeric(group.get(component), errors="coerce").dropna()
        summary[component] = float(component_series.mean()) if len(component_series) > 0 else None
    return summary


def summarize_direction_signal_breakdown_detail(
    trades_df: pd.DataFrame,
    df: pd.DataFrame,
) -> Dict[str, Dict[str, Any]]:
    analysis_df = attach_trade_signal_breakdown(trades_df, df)
    if analysis_df.empty:
        return {}

    summary: Dict[str, Dict[str, Any]] = {}
    for side in ["LONG", "SHORT"]:
        side_group = analysis_df[analysis_df["side"].astype(str) == side].copy()
        profit_group = side_group[side_group["outcome_bucket"] == "profit"].copy()
        loss_group = side_group[side_group["outcome_bucket"] == "loss"].copy()

        overall_summary = summarize_signal_breakdown_means(side_group)
        profit_summary = summarize_signal_breakdown_means(profit_group)
        loss_summary = summarize_signal_breakdown_means(loss_group)

        delta: Dict[str, Optional[float]] = {}
        abs_delta_values: List[float] = []
        for component in SIGNAL_BREAKDOWN_COMPONENTS:
            profit_avg = profit_summary.get(component)
            loss_avg = loss_summary.get(component)
            if profit_avg is None or loss_avg is None:
                delta[component] = None
                continue
            delta_value = float(profit_avg) - float(loss_avg)
            delta[component] = delta_value
            abs_delta_values.append(abs(delta_value))

        ranked_gaps = [
            (component, value)
            for component, value in delta.items()
            if value is not None
        ]
        ranked_gaps.sort(key=lambda item: (-abs(float(item[1])), item[0]))

        weak_signal_components = []
        for component in SIGNAL_BREAKDOWN_COMPONENTS:
            profit_avg = profit_summary.get(component)
            loss_avg = loss_summary.get(component)
            if profit_avg is None or loss_avg is None:
                continue
            if float(loss_avg) >= float(profit_avg) and float(loss_avg) > 0:
                weak_signal_components.append(component)
        weak_signal_components.sort(
            key=lambda component: (
                -float(loss_summary.get(component) or 0.0),
                float((profit_summary.get(component) or 0.0) - (loss_summary.get(component) or 0.0)),
                component,
            )
        )

        exit_detail: Dict[str, Dict[str, Optional[float]]] = {}
        if side == "LONG":
            for exit_bucket in ["stop_loss", "take_profit"]:
                exit_group = side_group[side_group["exit_bucket"] == exit_bucket].copy()
                exit_detail[exit_bucket] = summarize_signal_breakdown_means(exit_group)

        summary[side] = {
            "overall": overall_summary,
            "profit": profit_summary,
            "loss": loss_summary,
            "delta": delta,
            "avg_abs_gap": float(np.mean(abs_delta_values)) if abs_delta_values else None,
            "top_gap_components": ranked_gaps[:2],
            "weak_signal_components": weak_signal_components[:2],
            "exit_detail": exit_detail,
        }
    return summary


def format_signal_breakdown_mean_line(label: str, summary: Dict[str, Optional[float]]) -> str:
    if not summary or int(summary.get("count", 0) or 0) == 0:
        return f"  {label}: n=0"

    component_text = ", ".join(
        f"{SIGNAL_BREAKDOWN_LABELS[component]}={fmt_num(summary.get(component))}"
        for component in SIGNAL_BREAKDOWN_COMPONENTS
    )
    return (
        f"  {label}: n={int(summary.get('count', 0) or 0)}, "
        f"avg_score={fmt_num(summary.get('avg_entry_signal_score'))}, "
        f"score_std={fmt_num(summary.get('score_std'))} | {component_text}"
    )


def format_signal_breakdown_delta_line(label: str, delta: Dict[str, Optional[float]]) -> str:
    component_text = ", ".join(
        f"{SIGNAL_BREAKDOWN_LABELS[component]}={fmt_num(delta.get(component))}"
        for component in SIGNAL_BREAKDOWN_COMPONENTS
    )
    return f"  {label}: {component_text}"


def append_direction_signal_breakdown_block(
    lines: List[str],
    summary: Dict[str, Dict[str, Any]],
) -> None:
    lines.append("Direction x Signal Breakdown Detail")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    for side in ["LONG", "SHORT"]:
        side_summary = summary.get(side, {})
        if not side_summary:
            lines.append(f"  {side}: none")
            lines.append("")
            continue

        overall = side_summary.get("overall", {})
        profit = side_summary.get("profit", {})
        loss = side_summary.get("loss", {})
        avg_abs_gap = side_summary.get("avg_abs_gap")
        profit_count = int(profit.get("count", 0) or 0)
        loss_count = int(loss.get("count", 0) or 0)
        lines.append(
            f"  {side} base: n={int(overall.get('count', 0) or 0)}, "
            f"profit_n={profit_count}, loss_n={loss_count}, "
            f"avg_score={fmt_num(overall.get('avg_entry_signal_score'))}, "
            f"score_std={fmt_num(overall.get('score_std'))}, "
            f"avg_abs_gap={fmt_num(avg_abs_gap)}"
        )
        lines.append(format_signal_breakdown_mean_line(f"{side} profit", profit))
        lines.append(format_signal_breakdown_mean_line(f"{side} loss", loss))
        lines.append(format_signal_breakdown_delta_line(f"{side} profit-loss delta", side_summary.get("delta", {})))

        top_gap_components = side_summary.get("top_gap_components", [])
        if top_gap_components:
            top_gap_text = ", ".join(
                f"{SIGNAL_BREAKDOWN_LABELS[component]}={fmt_num(value)}"
                for component, value in top_gap_components
            )
            lines.append(f"  {side} biggest gaps: {top_gap_text}")

        weak_signal_components = side_summary.get("weak_signal_components", [])
        if weak_signal_components:
            weak_text = ", ".join(
                (
                    f"{SIGNAL_BREAKDOWN_LABELS[component]}(loss={fmt_num(loss.get(component))} "
                    f">= profit={fmt_num(profit.get(component))})"
                )
                for component in weak_signal_components
            )
            lines.append(f"  {side} high-score-but-weak candidates: {weak_text}")

        if side == "LONG":
            exit_detail = side_summary.get("exit_detail", {})
            lines.append(format_signal_breakdown_mean_line("LONG stop_loss", exit_detail.get("stop_loss", {})))
            lines.append(format_signal_breakdown_mean_line("LONG take_profit", exit_detail.get("take_profit", {})))

        lines.append("")


def summarize_long_pullback_audit(
    trades_df: pd.DataFrame,
    df: pd.DataFrame,
) -> Dict[str, Any]:
    analysis_df = attach_trade_signal_breakdown(trades_df, df)
    if analysis_df.empty:
        return {}

    long_df = analysis_df[analysis_df["side"].astype(str) == "LONG"].copy()
    if long_df.empty:
        return {}

    profit_df = long_df[long_df["outcome_bucket"] == "profit"].copy()
    loss_df = long_df[long_df["outcome_bucket"] == "loss"].copy()
    stop_df = long_df[long_df["exit_bucket"] == "stop_loss"].copy()
    take_df = long_df[long_df["exit_bucket"] == "take_profit"].copy()

    profit_pullback = summarize_signal_breakdown_means(profit_df).get("pullback_trigger_score")
    loss_pullback = summarize_signal_breakdown_means(loss_df).get("pullback_trigger_score")
    stop_pullback = summarize_signal_breakdown_means(stop_df).get("pullback_trigger_score")
    take_pullback = summarize_signal_breakdown_means(take_df).get("pullback_trigger_score")

    loss_pullback_series = pd.to_numeric(loss_df.get("pullback_trigger_score"), errors="coerce").dropna()
    high_pullback_loss_mask = pd.to_numeric(
        loss_df.get("pullback_trigger_score"),
        errors="coerce",
    ) >= LONG_PULLBACK_HIGH_SCORE_THRESHOLD
    high_pullback_loss_count = int(high_pullback_loss_mask.fillna(False).sum())
    loss_count = int(len(loss_df))
    high_pullback_loss_share = float(high_pullback_loss_count / loss_count * 100.0) if loss_count else None

    conclusion = "pullback signal unavailable"
    if not LONG_PULLBACK_SCORE_ENABLED:
        conclusion = "LONG pullback scoring is disabled in this run"
    elif profit_pullback is not None and loss_pullback is not None:
        if float(loss_pullback) >= float(profit_pullback):
            conclusion = "pullback appears over-rewarded in losing LONG trades"
        elif high_pullback_loss_count == 0:
            conclusion = "pullback appears discriminative"
        else:
            conclusion = "pullback shows some discrimination, but not cleanly"

    return {
        "long_pullback_score_enabled": bool(LONG_PULLBACK_SCORE_ENABLED),
        "profit_pullback_avg": profit_pullback,
        "loss_pullback_avg": loss_pullback,
        "stop_loss_pullback_avg": stop_pullback,
        "take_profit_pullback_avg": take_pullback,
        "profit_count": int(len(profit_df)),
        "loss_count": loss_count,
        "stop_loss_count": int(len(stop_df)),
        "take_profit_count": int(len(take_df)),
        "high_pullback_loss_count": high_pullback_loss_count,
        "high_pullback_loss_share_pct": high_pullback_loss_share,
        "high_pullback_threshold": float(LONG_PULLBACK_HIGH_SCORE_THRESHOLD),
        "loss_pullback_nonzero_share_pct": float((loss_pullback_series > 0).mean() * 100.0) if len(loss_pullback_series) else None,
        "conclusion": conclusion,
    }


def append_long_pullback_audit_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("LONG Pullback Audit")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(
        f"  long_pullback_score_enabled: {yes_no(bool(summary.get('long_pullback_score_enabled', False)))}"
    )
    lines.append(
        f"  LONG profit pullback avg: {fmt_num(summary.get('profit_pullback_avg'))} "
        f"(n={int(summary.get('profit_count', 0) or 0)})"
    )
    lines.append(
        f"  LONG loss pullback avg: {fmt_num(summary.get('loss_pullback_avg'))} "
        f"(n={int(summary.get('loss_count', 0) or 0)})"
    )
    lines.append(
        f"  LONG stop_loss pullback avg: {fmt_num(summary.get('stop_loss_pullback_avg'))} "
        f"(n={int(summary.get('stop_loss_count', 0) or 0)})"
    )
    lines.append(
        f"  LONG take_profit pullback avg: {fmt_num(summary.get('take_profit_pullback_avg'))} "
        f"(n={int(summary.get('take_profit_count', 0) or 0)})"
    )
    lines.append(
        f"  LONG high-pullback loss count (pullback>={fmt_num(summary.get('high_pullback_threshold'))}): "
        f"{int(summary.get('high_pullback_loss_count', 0) or 0)} "
        f"(share={fmt_num(summary.get('high_pullback_loss_share_pct'))}%)"
    )
    lines.append(
        f"  LONG loss trades with non-zero pullback: {fmt_num(summary.get('loss_pullback_nonzero_share_pct'))}%"
    )
    lines.append(f"  Conclusion: {summary.get('conclusion', 'N/A')}")
    lines.append("")


def summarize_performance_buckets(
    trades_df: pd.DataFrame,
    group_col: str,
    bucket_order: Optional[List[str]] = None,
    include_share: bool = False,
) -> Dict[str, Dict[str, Optional[float]]]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or group_col not in work.columns:
        return {}

    total_count = len(work)
    summary: Dict[str, Dict[str, Optional[float]]] = {}
    for key, group in work.groupby(group_col):
        pnl = pd.to_numeric(group["net_pnl"], errors="coerce").dropna()
        if len(pnl) == 0:
            continue
        item = {
            "count": int(len(group)),
            "win_rate": float((pnl > 0).mean() * 100) if len(group) else None,
            "net_pnl": float(pnl.sum()),
            "avg_pnl": float(pnl.mean()) if len(pnl) else None,
        }
        if include_share:
            item["share_pct"] = float(len(group) / total_count * 100.0) if total_count else None
        summary[str(key)] = item

    if not bucket_order:
        return summary

    ordered: Dict[str, Dict[str, Optional[float]]] = {}
    for key in bucket_order:
        if key in summary:
            ordered[key] = summary[key]
        else:
            ordered[key] = {
                "count": 0,
                "win_rate": None,
                "net_pnl": 0.0,
                "avg_pnl": None,
                **({"share_pct": 0.0} if include_share else {}),
            }
    for key, value in summary.items():
        if key not in ordered:
            ordered[key] = value
    return ordered


def summarize_entry_quality_label_stats(
    trades_df: pd.DataFrame,
) -> Dict[str, Dict[str, Optional[float]]]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "entry_quality_label" not in work.columns:
        return {}

    order = ["strong", "acceptable", "weak", "unknown"]
    summary: Dict[str, Dict[str, Optional[float]]] = {}
    for label in order:
        group = work[work["entry_quality_label"].astype(str) == label].copy()
        pnl = pd.to_numeric(group.get("net_pnl"), errors="coerce").dropna()
        gross_profit = float(pnl[pnl > 0].sum()) if len(pnl) else 0.0
        gross_loss = float(-pnl[pnl < 0].sum()) if len(pnl) else 0.0
        summary[label] = {
            "count": int(len(group)),
            "win_rate": float((pnl > 0).mean() * 100.0) if len(pnl) else None,
            "net_pnl": float(pnl.sum()) if len(pnl) else 0.0,
            "profit_factor": (gross_profit / gross_loss) if gross_loss > 0 else None,
            "early_failure_rate": float(group["is_early_failure"].mean() * 100.0) if len(group) else None,
        }

    extras = sorted(set(work["entry_quality_label"].astype(str)) - set(order))
    for label in extras:
        group = work[work["entry_quality_label"].astype(str) == label].copy()
        pnl = pd.to_numeric(group.get("net_pnl"), errors="coerce").dropna()
        gross_profit = float(pnl[pnl > 0].sum()) if len(pnl) else 0.0
        gross_loss = float(-pnl[pnl < 0].sum()) if len(pnl) else 0.0
        summary[label] = {
            "count": int(len(group)),
            "win_rate": float((pnl > 0).mean() * 100.0) if len(pnl) else None,
            "net_pnl": float(pnl.sum()) if len(pnl) else 0.0,
            "profit_factor": (gross_profit / gross_loss) if gross_loss > 0 else None,
            "early_failure_rate": float(group["is_early_failure"].mean() * 100.0) if len(group) else None,
        }
    return summary


def classify_early_failure_hold_bucket(hold_hours: Any) -> str:
    hold_value = pd.to_numeric(pd.Series([hold_hours]), errors="coerce").iloc[0]
    if pd.isna(hold_value):
        return "unknown"
    if hold_value <= 3:
        return "1-3h"
    if hold_value <= 6:
        return "4-6h"
    if hold_value <= 12:
        return "7-12h"
    return "12h+"


def summarize_early_failure_audit(
    trades_df: pd.DataFrame,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "side" not in work.columns:
        return {}

    bucket_order = ["1-3h", "4-6h", "7-12h", "12h+"]
    work["early_failure_hold_bucket"] = work["hold_hours"].apply(classify_early_failure_hold_bucket)

    summary: Dict[str, Any] = {
        "bucket_order": bucket_order,
        "directions": {},
        "by_market_state": {},
        "by_strategy_type": {},
        "overall_stop_loss_share": None,
        "dominant_market_state": None,
        "dominant_entry_quality_label": None,
        "takeaway": "early failures still need more context",
    }
    for side in ["LONG", "SHORT"]:
        side_group = work[work["side"].astype(str) == side].copy()
        direction_summary: Dict[str, Any] = {
            "buckets": {},
            "early_failure_share": 0.0,
        }

        total_count = int(len(side_group))
        if total_count > 0:
            early_failures = side_group[side_group["is_early_failure"]]
            direction_summary["early_failure_share"] = float(len(early_failures) / total_count * 100.0)

        for bucket in bucket_order:
            bucket_group = side_group[side_group["early_failure_bucket"].astype(str) == bucket].copy()
            pnl = pd.to_numeric(bucket_group.get("net_pnl"), errors="coerce").dropna()
            count = int(len(bucket_group))

            if count == 0 or len(pnl) == 0:
                direction_summary["buckets"][bucket] = {
                    "n": 0,
                    "win_rate": 0.0,
                    "pnl": 0.0,
                    "avg_pnl": None,
                    "stop_loss_share": 0.0,
                }
                continue

            direction_summary["buckets"][bucket] = {
                "n": count,
                "win_rate": float((pnl > 0).mean() * 100.0),
                "pnl": float(pnl.sum()),
                "avg_pnl": float(pnl.mean()),
                "stop_loss_share": float(bucket_group["exit_bucket"].astype(str).eq("stop_loss").mean() * 100.0),
            }

        summary["directions"][side] = direction_summary

    for group_col, target_key in [
        ("market_state_at_entry", "by_market_state"),
        ("strategy_type", "by_strategy_type"),
    ]:
        if group_col not in work.columns:
            continue
        for key, group in work.groupby(group_col):
            summary[target_key][str(key)] = {
                "count": int(len(group)),
                "early_failure_rate": float(group["is_early_failure"].mean() * 100.0) if len(group) else 0.0,
                "avg_pnl": float(pd.to_numeric(group["net_pnl"], errors="coerce").mean()) if len(group) else None,
            }

    early_failures = work[work["is_early_failure"]].copy()
    if not early_failures.empty:
        summary["overall_stop_loss_share"] = float(
            early_failures["exit_bucket"].astype(str).eq("stop_loss").mean() * 100.0
        )
        if "market_state_at_entry" in early_failures.columns:
            market_counts = early_failures["market_state_at_entry"].astype(str).value_counts()
            if len(market_counts) > 0:
                summary["dominant_market_state"] = str(market_counts.index[0])
        if "entry_quality_label" in early_failures.columns:
            quality_counts = early_failures["entry_quality_label"].astype(str).value_counts()
            if len(quality_counts) > 0:
                summary["dominant_entry_quality_label"] = str(quality_counts.index[0])
        if (
            summary.get("overall_stop_loss_share") is not None
            and float(summary["overall_stop_loss_share"]) >= 85.0
        ):
            summary["takeaway"] = (
                "early failures are still mostly immediate stop-outs, which points more to entry timing and continuation quality than to exit management"
            )
        elif summary.get("dominant_market_state") == "mixed":
            summary["takeaway"] = "early failures are clustering more inside mixed conditions"

    return summary


def append_performance_block(
    lines: List[str],
    title: str,
    summary: Dict[str, Dict[str, Optional[float]]],
    include_share: bool = False,
) -> None:
    lines.append(title)
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    for key, item in summary.items():
        line = (
            f"  {key}: n={item['count']}, win={fmt_num(item.get('win_rate'))}%, "
            f"pnl={fmt_num(item.get('net_pnl'))}, avg={fmt_num(item.get('avg_pnl'))}"
        )
        if include_share:
            line += f", share={fmt_num(item.get('share_pct'))}%"
        lines.append(line)
    lines.append("")


def append_atr_regime_review_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("ATR Regime Review")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    regimes = summary.get("regimes", {})
    for regime in ["low", "normal", "high"]:
        item = regimes.get(regime, {})
        lines.append(
            f"  {regime}: n={int(item.get('count', 0) or 0)}, "
            f"win={fmt_num(item.get('win_rate'))}%, "
            f"pnl={fmt_num(item.get('net_pnl'))}, "
            f"pf={fmt_num(item.get('profit_factor'))}, "
            f"early_failure_rate={fmt_num(item.get('early_failure_rate'))}%"
        )
    lines.append("")


def append_atr_early_failure_review_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("ATR x Early Failure Review")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  low_atr_early_failure_rate: {fmt_num(summary.get('low_atr_early_failure_rate'))}%")
    lines.append(f"  normal_atr_early_failure_rate: {fmt_num(summary.get('normal_atr_early_failure_rate'))}%")
    lines.append(f"  high_atr_early_failure_rate: {fmt_num(summary.get('high_atr_early_failure_rate'))}%")
    lines.append(
        f"  low_atr_short: n={int(summary.get('low_atr_short_trade_count', 0) or 0)}, "
        f"pnl={fmt_num(summary.get('low_atr_short_net_pnl'))}, "
        f"early_failure_rate={fmt_num(summary.get('low_atr_short_early_failure_rate'))}%"
    )
    lines.append(
        f"  low_atr_long: n={int(summary.get('low_atr_long_trade_count', 0) or 0)}, "
        f"pnl={fmt_num(summary.get('low_atr_long_net_pnl'))}, "
        f"early_failure_rate={fmt_num(summary.get('low_atr_long_early_failure_rate'))}%"
    )
    lines.append(f"  takeaway: {summary.get('simple_takeaway') or 'none'}")
    lines.append("")


def append_atr_risk_leadership_review_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("ATR Risk Leadership Review")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    regime_distribution = summary.get("current_atr_regime_distribution", {})
    regime_text = ", ".join(
        f"{regime}={int(regime_distribution.get(regime, 0) or 0)}"
        for regime in ["low", "normal", "high"]
    ) if regime_distribution else "none"
    lines.append(f"  current_atr_regime_distribution: {regime_text}")
    lines.append(f"  low_atr_risk_budget_multiplier: {fmt_num(summary.get('low_atr_risk_budget_multiplier'))}")
    lines.append(f"  normal_atr_risk_budget_multiplier: {fmt_num(summary.get('normal_atr_risk_budget_multiplier'))}")
    lines.append(f"  high_atr_risk_budget_multiplier: {fmt_num(summary.get('high_atr_risk_budget_multiplier'))}")
    lines.append(f"  atr_participation_posture_summary: {summary.get('atr_participation_posture_summary') or 'none'}")
    lines.append(f"  atr_takeaway: {summary.get('atr_takeaway') or 'none'}")
    lines.append("")


def append_early_failure_audit_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Early Failure Audit")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    bucket_order = summary.get("bucket_order", ["1-3h", "4-6h", "7-12h", "12h+"])
    directions = summary.get("directions", {})
    for side in ["LONG", "SHORT"]:
        side_summary = directions.get(
            side,
            {"buckets": {}, "early_failure_share": 0.0},
        )
        lines.append(f"  {side}")
        for bucket in bucket_order:
            item = side_summary.get("buckets", {}).get(
                bucket,
                {
                    "n": 0,
                    "win_rate": 0.0,
                    "pnl": 0.0,
                    "avg_pnl": None,
                    "stop_loss_share": 0.0,
                },
            )
            lines.append(
                f"    {bucket}: n={int(item.get('n', 0) or 0)}, "
                f"win_rate={fmt_num(item.get('win_rate'))}%, "
                f"pnl={fmt_num(item.get('pnl'))}, "
                f"avg_pnl={fmt_num(item.get('avg_pnl'))}, "
                f"stop_loss_share={fmt_num(item.get('stop_loss_share'))}%"
            )
        lines.append(
            f"  {side} early_failure_share: {fmt_num(side_summary.get('early_failure_share'))}%"
        )
        lines.append("")

    for title, key in [
        ("Early failure by market_state", "by_market_state"),
        ("Early failure by strategy_type", "by_strategy_type"),
    ]:
        lines.append(title)
        block = summary.get(key, {})
        if not block:
            lines.append("  none")
            lines.append("")
            continue
        for item_key, item in block.items():
            lines.append(
                f"  {item_key}: n={int(item.get('count', 0) or 0)}, "
                f"early_failure_rate={fmt_num(item.get('early_failure_rate'))}%, "
                f"avg_pnl={fmt_num(item.get('avg_pnl'))}"
            )
        lines.append("")

    lines.append(f"  overall_early_failure_stop_loss_share: {fmt_num(summary.get('overall_stop_loss_share'))}%")
    lines.append(f"  dominant_early_failure_market_state: {summary.get('dominant_market_state') or 'none'}")
    lines.append(f"  dominant_early_failure_entry_quality: {summary.get('dominant_entry_quality_label') or 'none'}")
    lines.append(f"  takeaway: {summary.get('takeaway') or 'none'}")
    lines.append("")


def append_side_diagnostics_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Side Diagnostics")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    side_stats = summary.get("side_stats", {})
    for side in ["long", "short"]:
        lines.append(
            f"  {side.upper()}: n={int(side_stats.get(f'{side}_trade_count', 0) or 0)}, "
            f"win_rate={fmt_num(side_stats.get(f'{side}_win_rate'))}%, "
            f"net_pnl={fmt_num(side_stats.get(f'{side}_net_pnl'))}, "
            f"profit_factor={fmt_num(side_stats.get(f'{side}_profit_factor'))}, "
            f"avg_hold_hours={fmt_num(side_stats.get(f'{side}_avg_hold_hours'))}, "
            f"early_failure_rate={fmt_num(side_stats.get(f'{side}_early_failure_rate'))}%"
        )

    lines.append(
        f"  short mixed early_failure_rate: {fmt_num(summary.get('short_mixed_failure_rate'))}%"
    )
    lines.append(
        f"  short trend early_failure_rate: {fmt_num(summary.get('short_trend_failure_rate'))}%"
    )
    lines.append(
        f"  short low-ADX early_failure_rate: {fmt_num(summary.get('short_low_adx_failure_rate'))}%"
    )
    lines.append(
        f"  short medium/high-ADX early_failure_rate: {fmt_num(summary.get('short_high_adx_failure_rate'))}%"
    )
    if summary.get("diagnosis_lines"):
        for line in summary["diagnosis_lines"]:
            lines.append(f"  insight: {line}")
    lines.append("")


def append_entry_quality_label_block(
    lines: List[str],
    summary: Dict[str, Dict[str, Optional[float]]],
) -> None:
    lines.append("Entry Quality Label Detail")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    for label, item in summary.items():
        lines.append(
            f"  {label}: n={int(item.get('count', 0) or 0)}, "
            f"win_rate={fmt_num(item.get('win_rate'))}%, "
            f"net_pnl={fmt_num(item.get('net_pnl'))}, "
            f"profit_factor={fmt_num(item.get('profit_factor'))}, "
            f"early_failure_rate={fmt_num(item.get('early_failure_rate'))}%"
        )
    lines.append("")


def summarize_score_label_alignment_focus(
    trades_df: pd.DataFrame,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty:
        return {}

    def bucket_metrics(group: pd.DataFrame) -> Dict[str, Optional[float]]:
        pnl = pd.to_numeric(group.get("net_pnl"), errors="coerce").dropna()
        gross_profit = float(pnl[pnl > 0].sum()) if len(pnl) else 0.0
        gross_loss = float(-pnl[pnl < 0].sum()) if len(pnl) else 0.0
        return {
            "count": int(len(group)),
            "net_pnl": float(pnl.sum()) if len(pnl) else 0.0,
            "avg_pnl": float(pnl.mean()) if len(pnl) else None,
            "win_rate": float((pnl > 0).mean() * 100.0) if len(pnl) else None,
            "profit_factor": (gross_profit / gross_loss) if gross_loss > 0 else None,
            "early_failure_rate": float(group["is_early_failure"].mean() * 100.0) if len(group) else None,
        }

    score_70_79 = work[(work["entry_signal_score"] >= 70) & (work["entry_signal_score"] <= 79)].copy()
    score_80_plus = work[work["entry_signal_score"] >= 80].copy()
    score_80_89 = work[work["score_noise_bucket"].astype(str) == "80-89"].copy()
    score_90_plus = work[work["score_noise_bucket"].astype(str) == "90+"].copy()
    strong_group = work[work["entry_quality_label"].astype(str) == "strong"].copy()
    acceptable_group = work[work["entry_quality_label"].astype(str) == "acceptable"].copy()
    high_score_acceptable_group = work[
        (work["score_noise_bucket"].astype(str) == "90+")
        & (work["entry_quality_label"].astype(str) == "acceptable")
    ].copy()

    summary: Dict[str, Any] = {
        "score_70_79": bucket_metrics(score_70_79),
        "score_80_plus": bucket_metrics(score_80_plus),
        "score_80_89": bucket_metrics(score_80_89),
        "score_90_plus": bucket_metrics(score_90_plus),
        "strong": bucket_metrics(strong_group),
        "acceptable": bucket_metrics(acceptable_group),
        "high_score_acceptable": bucket_metrics(high_score_acceptable_group),
        "score_noise_flag": False,
        "insight": "score/label alignment still needs work",
    }

    strong_pf = summary["strong"].get("profit_factor")
    acceptable_pf = summary["acceptable"].get("profit_factor")
    strong_early = summary["strong"].get("early_failure_rate")
    acceptable_early = summary["acceptable"].get("early_failure_rate")
    score_80_net = float(summary["score_80_plus"].get("net_pnl") or 0.0)
    score_70_net = float(summary["score_70_79"].get("net_pnl") or 0.0)
    score_80_89_avg = summary["score_80_89"].get("avg_pnl")
    score_90_avg = summary["score_90_plus"].get("avg_pnl")
    score_80_89_early = summary["score_80_89"].get("early_failure_rate")
    score_90_early = summary["score_90_plus"].get("early_failure_rate")
    high_score_acceptable_early = summary["high_score_acceptable"].get("early_failure_rate")

    if (
        strong_pf is not None
        and acceptable_pf is not None
        and float(strong_pf) >= float(acceptable_pf)
        and (strong_early is None or acceptable_early is None or float(strong_early) <= float(acceptable_early))
        and score_80_net >= score_70_net
    ):
        summary["insight"] = "score/label alignment improved"
    elif (
        strong_pf is not None
        and acceptable_pf is not None
        and float(strong_pf) >= float(acceptable_pf)
    ):
        summary["insight"] = "strong improved, but 80+ score bucket is still noisy"
    elif int(summary["strong"].get("count", 0) or 0) == 0:
        summary["insight"] = "strong became too sparse to judge alignment"

    if (
        score_80_89_avg is not None
        and score_90_avg is not None
        and (
            float(score_90_avg) < float(score_80_89_avg)
            or (
                score_80_89_early is not None
                and score_90_early is not None
                and float(score_90_early) > float(score_80_89_early)
            )
        )
    ):
        summary["score_noise_flag"] = True
        summary["insight"] = "extreme 90+ scores still look noisier than the 80-89 bucket"
    elif high_score_acceptable_early is not None and float(high_score_acceptable_early) >= 35.0:
        summary["score_noise_flag"] = True
        summary["insight"] = "90+ acceptable entries still carry a meaningful early-failure burden"

    return summary


def append_score_label_alignment_focus_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Score-Label Alignment Focus")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    score_70_79 = summary.get("score_70_79", {})
    score_80_plus = summary.get("score_80_plus", {})
    score_80_89 = summary.get("score_80_89", {})
    score_90_plus = summary.get("score_90_plus", {})
    strong = summary.get("strong", {})
    acceptable = summary.get("acceptable", {})
    high_score_acceptable = summary.get("high_score_acceptable", {})

    lines.append(f"  score_70_79_count: {int(score_70_79.get('count', 0) or 0)}")
    lines.append(f"  score_70_79_net_pnl: {fmt_num(score_70_79.get('net_pnl'))}")
    lines.append(f"  score_70_79_avg_pnl: {fmt_num(score_70_79.get('avg_pnl'))}")
    lines.append(f"  score_80_plus_count: {int(score_80_plus.get('count', 0) or 0)}")
    lines.append(f"  score_80_plus_net_pnl: {fmt_num(score_80_plus.get('net_pnl'))}")
    lines.append(f"  score_80_89_count: {int(score_80_89.get('count', 0) or 0)}")
    lines.append(f"  score_80_89_avg_pnl: {fmt_num(score_80_89.get('avg_pnl'))}")
    lines.append(f"  score_90_plus_count: {int(score_90_plus.get('count', 0) or 0)}")
    lines.append(f"  score_90_plus_avg_pnl: {fmt_num(score_90_plus.get('avg_pnl'))}")
    lines.append(f"  score_90_plus_early_failure_rate: {fmt_num(score_90_plus.get('early_failure_rate'))}%")
    lines.append(f"  strong_count: {int(strong.get('count', 0) or 0)}")
    lines.append(f"  strong_net_pnl: {fmt_num(strong.get('net_pnl'))}")
    lines.append(f"  strong_profit_factor: {fmt_num(strong.get('profit_factor'))}")
    lines.append(f"  strong_early_failure_rate: {fmt_num(strong.get('early_failure_rate'))}%")
    lines.append(f"  acceptable_count: {int(acceptable.get('count', 0) or 0)}")
    lines.append(f"  acceptable_net_pnl: {fmt_num(acceptable.get('net_pnl'))}")
    lines.append(f"  acceptable_profit_factor: {fmt_num(acceptable.get('profit_factor'))}")
    lines.append(f"  acceptable_early_failure_rate: {fmt_num(acceptable.get('early_failure_rate'))}%")
    lines.append(f"  high_score_acceptable_count: {int(high_score_acceptable.get('count', 0) or 0)}")
    lines.append(f"  high_score_acceptable_net_pnl: {fmt_num(high_score_acceptable.get('net_pnl'))}")
    lines.append(f"  high_score_acceptable_early_failure_rate: {fmt_num(high_score_acceptable.get('early_failure_rate'))}%")
    lines.append(f"  score_noise_flag: {yes_no(bool(summary.get('score_noise_flag', False)))}")
    lines.append(f"  insight: {summary.get('insight')}")
    lines.append("")


def summarize_symbol_performance_detail(
    trades_df: pd.DataFrame,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "symbol" not in work.columns:
        return {}

    summary: Dict[str, Any] = {
        "symbols": {},
        "insight": "",
    }
    symbol_order = [spec["symbol"] for spec in enabled_symbol_specs()]
    for symbol in symbol_order:
        group = work[work["symbol"].astype(str) == str(symbol)].copy()
        pnl = pd.to_numeric(group.get("net_pnl"), errors="coerce").dropna()
        gross_profit = float(pnl[pnl > 0].sum()) if len(pnl) else 0.0
        gross_loss = float(-pnl[pnl < 0].sum()) if len(pnl) else 0.0
        summary["symbols"][symbol] = {
            "count": int(len(group)),
            "win_rate": float((pnl > 0).mean() * 100.0) if len(pnl) else None,
            "net_pnl": float(pnl.sum()) if len(pnl) else 0.0,
            "profit_factor": (gross_profit / gross_loss) if gross_loss > 0 else None,
            "avg_hold_hours": float(pd.to_numeric(group.get("hold_hours"), errors="coerce").mean()) if len(group) else None,
            "early_failure_rate": float(group["is_early_failure"].mean() * 100.0) if len(group) else None,
        }

    populated = [
        (symbol, item)
        for symbol, item in summary["symbols"].items()
        if int(item.get("count", 0) or 0) > 0
    ]
    if populated:
        best_symbol, best_item = max(populated, key=lambda item: float(item[1].get("net_pnl") or 0.0))
        worst_symbol, worst_item = min(populated, key=lambda item: float(item[1].get("net_pnl") or 0.0))
        summary["insight"] = (
            f"top contributor: {best_symbol} ({fmt_num(best_item.get('net_pnl'))}); "
            f"weakest now: {worst_symbol} ({fmt_num(worst_item.get('net_pnl'))})"
        )
        if best_symbol == worst_symbol:
            summary["insight"] = f"single active contributor now: {best_symbol}"
    else:
        summary["insight"] = "no symbol-level trades yet"
    return summary


def append_symbol_performance_detail_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Symbol Performance Detail")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    for symbol in [spec["symbol"] for spec in enabled_symbol_specs()]:
        item = summary.get("symbols", {}).get(symbol, {})
        lines.append(
            f"  {symbol}: trade_count={int(item.get('count', 0) or 0)}, "
            f"win_rate={fmt_num(item.get('win_rate'))}%, "
            f"net_pnl={fmt_num(item.get('net_pnl'))}, "
            f"profit_factor={fmt_num(item.get('profit_factor'))}, "
            f"avg_hold_hours={fmt_num(item.get('avg_hold_hours'))}, "
            f"early_failure_rate={fmt_num(item.get('early_failure_rate'))}%"
        )
    lines.append(f"  insight: {summary.get('insight') or 'none'}")
    lines.append("")


def summarize_symbol_policy_snapshot() -> Dict[str, Any]:
    snapshot: Dict[str, Any] = {
        "symbols": {},
        "observer_only_symbols": [],
        "disabled_sides": {},
        "insight": "",
    }
    tradable_labels: List[str] = []
    observer_only_labels: List[str] = []

    for spec in enabled_symbol_specs():
        symbol = str(spec["symbol"])
        policy = symbol_policy_for_spec(spec)
        disabled_sides: List[str] = []
        if not policy["allow_long"]:
            disabled_sides.append("LONG")
        if not policy["allow_short"]:
            disabled_sides.append("SHORT")
        snapshot["symbols"][symbol] = {
            "enable_trading": policy["enable_trading"],
            "observer_only": policy["observer_only"] or (not policy["enable_trading"]),
            "allow_long": policy["allow_long"],
            "allow_short": policy["allow_short"],
            "override_applied": policy.get("override_applied", False),
            "coin_class": coin_class_for_spec(spec),
            "policy_posture": effective_policy_posture_for_spec(spec, policy=policy),
            "graduation_guardrails": conservative_policy_lock_reasons(spec, policy),
            "summary": symbol_policy_summary_text(spec),
        }
        snapshot["disabled_sides"][symbol] = disabled_sides
        if snapshot["symbols"][symbol]["observer_only"]:
            snapshot["observer_only_symbols"].append(symbol)
            observer_only_labels.append(symbol)
        else:
            tradable_labels.append(
                f"{symbol}({'long+short' if policy['allow_long'] and policy['allow_short'] else 'long-only' if policy['allow_long'] else 'restricted'})"
            )

    tradable_text = ", ".join(tradable_labels) if tradable_labels else "none"
    observer_text = ", ".join(observer_only_labels) if observer_only_labels else "none"
    snapshot["insight"] = (
        f"tradable now: {tradable_text}; observer-only now: {observer_text}"
    )
    return snapshot


def current_policy_label_for_spec(spec: Dict[str, Any]) -> str:
    policy = symbol_policy_for_spec(spec)
    if not policy["enable_trading"] or policy["observer_only"] or (not policy["allow_long"] and not policy["allow_short"]):
        return "observer_only"
    if policy["allow_long"] and policy["allow_short"]:
        return "keep_tradable"
    if policy["allow_long"] and not policy["allow_short"]:
        return "long_only"
    if policy["allow_short"] and not policy["allow_long"]:
        return "short_disabled"
    return "observer_only"


def policy_conservativeness_rank(policy_label: str) -> int:
    normalized = str(policy_label or "").strip().lower()
    if normalized == "keep_tradable":
        return 0
    if normalized in {"long_only", "short_disabled"}:
        return 1
    if normalized in {"observer_only", "observer_only_candidate"}:
        return 2
    return 1


def policy_alignment_status(current_policy: str, recommended_policy: str) -> str:
    current_rank = policy_conservativeness_rank(current_policy)
    recommended_rank = policy_conservativeness_rank(recommended_policy)
    if current_rank == recommended_rank:
        return "aligned"
    if current_rank > recommended_rank:
        return "more_conservative_than_recommended"
    return "less_conservative_than_recommended"


def append_symbol_policy_snapshot_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Symbol Policy Snapshot")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    for spec in enabled_symbol_specs():
        symbol = str(spec["symbol"])
        item = summary.get("symbols", {}).get(symbol, {})
        disabled_sides = summary.get("disabled_sides", {}).get(symbol, [])
        lines.append(
            f"  {symbol} policy: enable_trading={yes_no(bool(item.get('enable_trading', True)))}, "
            f"observer_only={yes_no(bool(item.get('observer_only', False)))}, "
            f"allow_long={yes_no(bool(item.get('allow_long', True)))}, "
            f"allow_short={yes_no(bool(item.get('allow_short', True)))}, "
            f"override_applied={yes_no(bool(item.get('override_applied', False)))}, "
            f"disabled_sides={','.join(disabled_sides) if disabled_sides else 'none'}, "
            f"policy_context={item.get('summary') or 'none'}"
        )
    lines.append(
        f"  observer_only_symbols: {', '.join(summary.get('observer_only_symbols', [])) or 'none'}"
    )
    lines.append(f"  insight: {summary.get('insight') or 'none'}")
    lines.append("")


def summarize_symbol_side_diagnostics_detail(
    trades_df: pd.DataFrame,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "symbol" not in work.columns or "side" not in work.columns:
        return {}

    summary: Dict[str, Any] = {"symbols": {}}
    for spec in enabled_symbol_specs():
        symbol = str(spec["symbol"])
        summary["symbols"][symbol] = {}
        for side in ["LONG", "SHORT"]:
            group = work[
                (work["symbol"].astype(str) == symbol) &
                (work["side"].astype(str) == side)
            ].copy()
            pnl = pd.to_numeric(group.get("net_pnl"), errors="coerce").dropna()
            gross_profit = float(pnl[pnl > 0].sum()) if len(pnl) else 0.0
            gross_loss = float(-pnl[pnl < 0].sum()) if len(pnl) else 0.0
            summary["symbols"][symbol][side] = {
                "trade_count": int(len(group)),
                "win_rate": float((pnl > 0).mean() * 100.0) if len(pnl) else None,
                "net_pnl": float(pnl.sum()) if len(pnl) else 0.0,
                "profit_factor": (gross_profit / gross_loss) if gross_loss > 0 else None,
                "avg_hold_hours": float(pd.to_numeric(group.get("hold_hours"), errors="coerce").mean()) if len(group) else None,
                "early_failure_rate": float(group["is_early_failure"].mean() * 100.0) if len(group) else None,
                "stop_loss_share": float((group["exit_bucket"].astype(str) == "stop_loss").mean() * 100.0) if len(group) else None,
            }
    return summary


def append_symbol_side_diagnostics_detail_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Symbol x Side Diagnostics Detail")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    for spec in enabled_symbol_specs():
        symbol = str(spec["symbol"])
        for side in ["LONG", "SHORT"]:
            item = summary.get("symbols", {}).get(symbol, {}).get(side, {})
            lines.append(
                f"  {symbol} {side}: trade_count={int(item.get('trade_count', 0) or 0)}, "
                f"win_rate={fmt_num(item.get('win_rate'))}%, "
                f"net_pnl={fmt_num(item.get('net_pnl'))}, "
                f"profit_factor={fmt_num(item.get('profit_factor'))}, "
                f"avg_hold_hours={fmt_num(item.get('avg_hold_hours'))}, "
                f"early_failure_rate={fmt_num(item.get('early_failure_rate'))}%, "
                f"stop_loss_share={fmt_num(item.get('stop_loss_share'))}%"
            )
    lines.append("")


def summarize_symbol_policy_recommendation(
    trades_df: pd.DataFrame,
) -> Dict[str, Any]:
    side_summary = summarize_symbol_side_diagnostics_detail(trades_df)
    performance_summary = summarize_symbol_performance_detail(trades_df)
    recommendation: Dict[str, Any] = {"symbols": {}, "insight": ""}
    recommendations_seen: List[str] = []
    more_aggressive_symbols: List[str] = []

    for spec in enabled_symbol_specs():
        symbol = str(spec["symbol"])
        current_policy = current_policy_label_for_spec(spec)
        long_item = side_summary.get("symbols", {}).get(symbol, {}).get("LONG", {})
        short_item = side_summary.get("symbols", {}).get(symbol, {}).get("SHORT", {})
        symbol_item = performance_summary.get("symbols", {}).get(symbol, {})

        long_count = int(long_item.get("trade_count", 0) or 0)
        long_net = float(long_item.get("net_pnl", 0.0) or 0.0)
        long_pf = long_item.get("profit_factor")
        long_early = long_item.get("early_failure_rate")
        long_stop_share = long_item.get("stop_loss_share")
        short_count = int(short_item.get("trade_count", 0) or 0)
        short_net = float(short_item.get("net_pnl", 0.0) or 0.0)
        short_pf = short_item.get("profit_factor")
        symbol_net = float(symbol_item.get("net_pnl", 0.0) or 0.0)

        long_healthy = (
            long_count >= 8
            and long_net > 0
            and long_pf is not None
            and float(long_pf) >= 1.10
        )
        short_healthy = (
            short_count >= 6
            and short_net > 0
            and short_pf is not None
            and float(short_pf) >= 1.05
        )
        long_weak = (
            long_count >= 8
            and long_net <= 0
            and (long_pf is None or float(long_pf) < 1.02)
            and (
                (long_early is not None and float(long_early) >= 50.0)
                or (long_stop_share is not None and float(long_stop_share) >= 55.0)
            )
        )

        if long_healthy and short_healthy:
            recommended_policy = "keep_tradable"
            reason = "both LONG and SHORT remain profitable with acceptable stability"
        elif long_healthy and (not symbol_policy_for_spec(spec)["allow_short"] or short_count == 0 or short_net <= 0):
            recommended_policy = "long_only"
            reason = "LONG is healthy while SHORT is disabled or not needed right now"
        elif long_weak and symbol_net <= 0:
            recommended_policy = "observer_only_candidate"
            reason = "active LONG side is weak: negative pnl, PF below 1, and failure/stop share are elevated"
        elif current_policy == "keep_tradable":
            recommended_policy = "keep_tradable"
            reason = "current tradable profile still has no clear side-level failure"
        else:
            recommended_policy = current_policy
            if current_policy == "observer_only":
                reason = "observer-only now matches the cleaner posture for this symbol"
            else:
                reason = "current policy still looks acceptable; keep observing before tightening further"

        alignment_status = policy_alignment_status(current_policy, recommended_policy)
        recommendation["symbols"][symbol] = {
            "current_policy": current_policy,
            "recommended_policy": recommended_policy,
            "alignment_status": alignment_status,
            "reason": reason,
        }
        recommendations_seen.append(f"{symbol}->{recommended_policy}")
        if alignment_status == "less_conservative_than_recommended":
            more_aggressive_symbols.append(symbol)

    if more_aggressive_symbols:
        recommendation["insight"] = (
            f"still more aggressive than recommended: {', '.join(more_aggressive_symbols)}"
        )
    else:
        recommendation["insight"] = "current live posture is aligned with or more conservative than recommendations"
    return recommendation


def append_symbol_policy_recommendation_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Symbol Policy Recommendation")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    for spec in enabled_symbol_specs():
        symbol = str(spec["symbol"])
        item = summary.get("symbols", {}).get(symbol, {})
        lines.append(
            f"  {symbol}: current_policy={item.get('current_policy')}, "
            f"recommended_policy={item.get('recommended_policy')}, "
            f"alignment_status={item.get('alignment_status')}, "
            f"recommendation_reason={item.get('reason') or 'none'}"
        )
    lines.append(f"  insight: {summary.get('insight') or 'none'}")
    lines.append("")


def append_policy_alignment_review_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Policy Alignment Review")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    for spec in enabled_symbol_specs():
        symbol = str(spec["symbol"])
        item = summary.get("symbols", {}).get(symbol, {})
        lines.append(
            f"  {symbol}: current_policy={item.get('current_policy')}, "
            f"recommended_policy={item.get('recommended_policy')}, "
            f"alignment_status={item.get('alignment_status')}"
        )
    lines.append(f"  insight: {summary.get('insight') or 'none'}")
    lines.append("")


def summarize_sol_observer_only_experiment_review(
    baseline_stats: Dict[str, Any],
    baseline_symbol_summary: Dict[str, Any],
    experiment_stats: Dict[str, Any],
    experiment_symbol_summary: Dict[str, Any],
    baseline_sol_policy: str,
    experiment_sol_policy: str,
) -> Dict[str, Any]:
    baseline_sol = baseline_symbol_summary.get("symbols", {}).get("SOL/USDT:USDT", {})
    experiment_sol = experiment_symbol_summary.get("symbols", {}).get("SOL/USDT:USDT", {})
    net_delta = float(experiment_stats.get("net_pnl", 0.0) or 0.0) - float(baseline_stats.get("net_pnl", 0.0) or 0.0)
    pf_delta = (
        float(experiment_stats.get("profit_factor") or 0.0) -
        float(baseline_stats.get("profit_factor") or 0.0)
    )
    dd_delta = (
        float(experiment_stats.get("max_drawdown_pct") or 0.0) -
        float(baseline_stats.get("max_drawdown_pct") or 0.0)
    )

    if net_delta > 0 and pf_delta >= 0 and dd_delta <= 0:
        takeaway = "SOL observer-only improves the portfolio cleanly and should likely replace long-only."
    elif net_delta >= 0 and dd_delta <= 0:
        takeaway = "SOL observer-only looks cleaner overall, even if the edge is modest."
    else:
        takeaway = "SOL observer-only does not clearly improve the baseline yet; keep observing before hardening policy."

    return {
        "baseline_policy_for_SOL": baseline_sol_policy,
        "experiment_policy_for_SOL": experiment_sol_policy,
        "baseline_total_trades": int(baseline_stats.get("total_trades", 0) or 0),
        "experiment_total_trades": int(experiment_stats.get("total_trades", 0) or 0),
        "baseline_net_pnl": float(baseline_stats.get("net_pnl", 0.0) or 0.0),
        "experiment_net_pnl": float(experiment_stats.get("net_pnl", 0.0) or 0.0),
        "baseline_profit_factor": baseline_stats.get("profit_factor"),
        "experiment_profit_factor": experiment_stats.get("profit_factor"),
        "baseline_max_drawdown": baseline_stats.get("max_drawdown_pct"),
        "experiment_max_drawdown": experiment_stats.get("max_drawdown_pct"),
        "baseline_SOL_net_pnl": float(baseline_sol.get("net_pnl", 0.0) or 0.0),
        "experiment_SOL_net_pnl": float(experiment_sol.get("net_pnl", 0.0) or 0.0),
        "takeaway": takeaway,
    }


def append_sol_observer_only_experiment_review_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    if not summary:
        return
    lines.append("SOL Observer-Only Experiment Review")
    lines.append(f"  baseline_policy_for_SOL: {summary.get('baseline_policy_for_SOL')}")
    lines.append(f"  experiment_policy_for_SOL: {summary.get('experiment_policy_for_SOL')}")
    lines.append(f"  baseline_total_trades: {int(summary.get('baseline_total_trades', 0) or 0)}")
    lines.append(f"  experiment_total_trades: {int(summary.get('experiment_total_trades', 0) or 0)}")
    lines.append(f"  baseline_net_pnl: {fmt_num(summary.get('baseline_net_pnl'))}")
    lines.append(f"  experiment_net_pnl: {fmt_num(summary.get('experiment_net_pnl'))}")
    lines.append(f"  baseline_profit_factor: {fmt_num(summary.get('baseline_profit_factor'))}")
    lines.append(f"  experiment_profit_factor: {fmt_num(summary.get('experiment_profit_factor'))}")
    lines.append(f"  baseline_max_drawdown: {fmt_num(summary.get('baseline_max_drawdown'))}%")
    lines.append(f"  experiment_max_drawdown: {fmt_num(summary.get('experiment_max_drawdown'))}%")
    lines.append(f"  baseline_SOL_net_pnl: {fmt_num(summary.get('baseline_SOL_net_pnl'))}")
    lines.append(f"  experiment_SOL_net_pnl: {fmt_num(summary.get('experiment_SOL_net_pnl'))}")
    lines.append(f"  experiment_takeaway: {summary.get('takeaway') or 'none'}")
    lines.append("")


def symbol_policy_status_hint(
    symbol: str,
    recommendation_item: Dict[str, Any],
) -> str:
    recommended = str(recommendation_item.get("recommended_policy") or "")
    alignment = str(recommendation_item.get("alignment_status") or "")
    if alignment == "less_conservative_than_recommended":
        return "current policy is still more aggressive than the recommendation"
    if alignment == "more_conservative_than_recommended":
        return "current policy is already more conservative than the recommendation"
    if recommended == "keep_tradable":
        return "fully tradable and healthy"
    if recommended == "long_only":
        return "long-only remains the cleaner posture"
    if recommended == "observer_only":
        return "observer-only is now the cleaner posture"
    if recommended == "observer_only_candidate":
        return "current tradable side looks weak; observer-only candidate"
    if recommended == "short_disabled":
        return "short side should stay disabled"
    return f"under review for {symbol}"


def dashboard_focus_sort_key(
    result: Dict[str, Any],
    recommendation_item: Optional[Dict[str, Any]] = None,
) -> Tuple[int, int, int, int, int, int, int, float, int]:
    gate = result.get("gate", {})
    signal = result.get("signal", {})
    realtime_observation = dict(result.get("realtime_observation", {}) or {})
    reasons = list(gate.get("reject_reasons", gate.get("reasons", [])) or [])
    label = str(signal.get("selected_entry_quality_label") or "unknown")
    label_rank = {
        "strong": 3,
        "acceptable": 2,
        "weak": 1,
        "unknown": 0,
        "none": 0,
    }.get(label, 0)
    policy_block = 1 if any(str(reason).startswith("symbol_policy_") for reason in reasons) else 0
    allow_rank = 1 if bool(gate.get("allow", False)) else 0
    closeness_rank = -len(reasons)
    recommendation_rank = {
        "keep_tradable": 3,
        "long_only": 2,
        "short_disabled": 2,
        "observer_only_candidate": 1,
    }.get(str((recommendation_item or {}).get("recommended_policy") or ""), 2)
    alignment_rank = {
        "aligned": 2,
        "more_conservative_than_recommended": 1,
        "less_conservative_than_recommended": 0,
    }.get(str((recommendation_item or {}).get("alignment_status") or ""), 1)
    breakout_rank = 1 if bool(realtime_observation.get("realtime_breakout_watch", False)) else 0
    realtime_activity_score = realtime_observation.get("realtime_activity_score", 0.0)
    if pd.isna(realtime_activity_score):
        realtime_activity_score = 0.0
    return (
        allow_rank,
        alignment_rank,
        recommendation_rank,
        label_rank,
        -policy_block,
        closeness_rank,
        breakout_rank,
        float(realtime_activity_score or 0.0),
        int(signal.get("score", 0) or 0),
    )


def append_reject_reason_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Reject Reasons")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append("  Primary Reject Reasons Top List")
    primary_top = summary.get("primary_top_counts", summary.get("top_counts", {}))
    if primary_top:
        for key, count in primary_top.items():
            lines.append(f"    {key}: {count}")
    else:
        lines.append("    none")

    primary_by_state = summary.get("primary_by_state", summary.get("by_state", {}))
    if primary_by_state:
        lines.append("  Primary by market_state")
        for state_key, items in primary_by_state.items():
            joined = ", ".join(f"{key}={value}" for key, value in items.items()) if items else "none"
            lines.append(f"    {state_key}: {joined}")

    lines.append("  Full Reject Reasons Breakdown Top List")
    full_top = summary.get("full_top_counts", {})
    if full_top:
        for key, count in full_top.items():
            lines.append(f"    {key}: {count}")
    else:
        lines.append("    none")

    full_by_state = summary.get("full_by_state", {})
    if full_by_state:
        lines.append("  Full breakdown by market_state")
        for state_key, items in full_by_state.items():
            joined = ", ".join(f"{key}={value}" for key, value in items.items()) if items else "none"
            lines.append(f"    {state_key}: {joined}")
    lines.append("")


def classify_short_early_failure_score_bucket(score: Any) -> str:
    score_value = pd.to_numeric(pd.Series([score]), errors="coerce").iloc[0]
    if pd.isna(score_value):
        return "unknown"
    if score_value < 60:
        return "<60"
    if score_value <= 69:
        return "60-69"
    if score_value <= 79:
        return "70-79"
    return "80+"


def summarize_short_failure_group_metrics(group: pd.DataFrame) -> Dict[str, Optional[float]]:
    pnl = pd.to_numeric(group.get("net_pnl"), errors="coerce").dropna()
    scores = pd.to_numeric(group.get("entry_signal_score"), errors="coerce").dropna()
    return {
        "n": int(len(group)),
        "win_rate": float((pnl > 0).mean() * 100.0) if len(group) else 0.0,
        "pnl": float(pnl.sum()) if len(pnl) else 0.0,
        "avg_pnl": float(pnl.mean()) if len(pnl) else None,
        "avg_signal_score": float(scores.mean()) if len(scores) else None,
    }


def summarize_short_failure_share_groups(
    group: pd.DataFrame,
    group_col: str,
    bucket_order: List[str],
) -> Dict[str, Dict[str, Optional[float]]]:
    summary: Dict[str, Dict[str, Optional[float]]] = {}
    total_count = int(len(group))
    if group_col not in group.columns:
        for bucket in bucket_order:
            summary[bucket] = {"n": 0, "share_pct": 0.0, "avg_pnl": None}
        return summary

    for bucket in bucket_order:
        bucket_group = group[group[group_col].astype(str) == str(bucket)].copy()
        pnl = pd.to_numeric(bucket_group.get("net_pnl"), errors="coerce").dropna()
        count = int(len(bucket_group))
        summary[bucket] = {
            "n": count,
            "share_pct": float(count / total_count * 100.0) if total_count else 0.0,
            "avg_pnl": float(pnl.mean()) if len(pnl) else None,
        }

    extras = sorted(
        key
        for key in group[group_col].fillna("None").astype(str).unique().tolist()
        if key not in summary and key != "unknown"
    )
    for bucket in extras:
        bucket_group = group[group[group_col].astype(str) == str(bucket)].copy()
        pnl = pd.to_numeric(bucket_group.get("net_pnl"), errors="coerce").dropna()
        count = int(len(bucket_group))
        summary[bucket] = {
            "n": count,
            "share_pct": float(count / total_count * 100.0) if total_count else 0.0,
            "avg_pnl": float(pnl.mean()) if len(pnl) else None,
        }
    return summary


def build_short_early_failure_analysis(
    trades_df: pd.DataFrame,
    df: pd.DataFrame,
) -> pd.DataFrame:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "side" not in work.columns:
        return pd.DataFrame()

    work = work[work["side"].astype(str) == "SHORT"].copy()
    if work.empty:
        return work

    work["short_failure_group"] = "SHORT non-early-failure"
    work.loc[
        work["is_early_failure"],
        "short_failure_group",
    ] = "SHORT early failure"
    work["short_failure_score_bucket"] = work["entry_signal_score"].apply(classify_short_early_failure_score_bucket)

    field_map = {
        "trend_score": None,
        "momentum_score": "momentum_score",
        "pullback_score": "pullback_trigger_score",
        "volatility_score": None,
        "breakout_score": "breakout_quality_score",
        "continuation_score": "continuation_quality_score",
    }

    breakdown_df = attach_trade_signal_breakdown(trades_df, df)
    if not breakdown_df.empty:
        merge_keys = ["trade_id"] if "trade_id" in work.columns and "trade_id" in breakdown_df.columns else ["entry_time", "exit_time", "side"]
        merge_cols = merge_keys + [
            component
            for component in SIGNAL_BREAKDOWN_COMPONENTS
            if component not in {"breakout_quality_score", "continuation_quality_score"}
        ]
        breakdown_short = breakdown_df[breakdown_df["side"].astype(str) == "SHORT"][merge_cols].copy()
        work = work.merge(breakdown_short, on=merge_keys, how="left")

    for target_field, source_field in field_map.items():
        if source_field is None:
            work[target_field] = np.nan
            continue
        if source_field not in work.columns:
            work[target_field] = np.nan
            continue
        work[target_field] = pd.to_numeric(work[source_field], errors="coerce")
    return work


def summarize_short_early_failure_breakdown(
    trades_df: pd.DataFrame,
    df: pd.DataFrame,
) -> Dict[str, Any]:
    work = build_short_early_failure_analysis(trades_df, df)
    if work.empty:
        return {}

    group_order = ["SHORT early failure", "SHORT non-early-failure"]
    breakdown_fields = [
        "trend_score",
        "momentum_score",
        "pullback_score",
        "volatility_score",
        "breakout_score",
        "continuation_score",
    ]
    summary: Dict[str, Any] = {
        "groups": {},
        "breakdown_fields": breakdown_fields,
        "breakdown_availability": {},
        "early_failure_by_market_state": {},
        "early_failure_score_buckets": {},
    }

    for field in breakdown_fields:
        available = field in work.columns and pd.to_numeric(work.get(field), errors="coerce").notna().any()
        summary["breakdown_availability"][field] = bool(available)

    for group_name in group_order:
        group = work[work["short_failure_group"] == group_name].copy()
        group_summary = summarize_short_failure_group_metrics(group)
        breakdown_means: Dict[str, Optional[float]] = {}
        for field in breakdown_fields:
            if not summary["breakdown_availability"].get(field, False):
                breakdown_means[field] = None
                continue
            series = pd.to_numeric(group.get(field), errors="coerce").dropna()
            breakdown_means[field] = float(series.mean()) if len(series) else None
        group_summary["breakdown_means"] = breakdown_means
        summary["groups"][group_name] = group_summary

    early_group = work[work["short_failure_group"] == "SHORT early failure"].copy()
    summary["early_failure_by_market_state"] = summarize_short_failure_share_groups(
        early_group,
        "market_state_at_entry",
        ["trend", "mixed", "range", "None"],
    )
    summary["early_failure_score_buckets"] = summarize_short_failure_share_groups(
        early_group,
        "short_failure_score_bucket",
        ["<60", "60-69", "70-79", "80+"],
    )
    return summary


def append_short_early_failure_breakdown_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Short Early Failure Breakdown")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    groups = summary.get("groups", {})
    for group_name in ["SHORT early failure", "SHORT non-early-failure"]:
        group_summary = groups.get(group_name, {})
        lines.append(
            f"  {group_name}: n={int(group_summary.get('n', 0) or 0)}, "
            f"win_rate={fmt_num(group_summary.get('win_rate'))}%, "
            f"pnl={fmt_num(group_summary.get('pnl'))}, "
            f"avg_pnl={fmt_num(group_summary.get('avg_pnl'))}, "
            f"avg_signal_score={fmt_num(group_summary.get('avg_signal_score'))}"
        )

    lines.append("  breakdown means")
    availability = summary.get("breakdown_availability", {})
    group_labels = ["SHORT early failure", "SHORT non-early-failure"]
    for field in summary.get("breakdown_fields", []):
        if not availability.get(field, False):
            lines.append(f"    {field}: unavailable")
            continue
        early_value = groups.get(group_labels[0], {}).get("breakdown_means", {}).get(field)
        non_early_value = groups.get(group_labels[1], {}).get("breakdown_means", {}).get(field)
        lines.append(
            f"    {field}: early={fmt_num(early_value)}, non_early={fmt_num(non_early_value)}"
        )

    lines.append("  SHORT early failure by market_state")
    for key, item in summary.get("early_failure_by_market_state", {}).items():
        lines.append(
            f"    {key}: n={int(item.get('n', 0) or 0)}, "
            f"share={fmt_num(item.get('share_pct'))}%, "
            f"avg_pnl={fmt_num(item.get('avg_pnl'))}"
        )

    lines.append("  SHORT early failure score buckets")
    for key, item in summary.get("early_failure_score_buckets", {}).items():
        lines.append(
            f"    {key}: n={int(item.get('n', 0) or 0)}, "
            f"share={fmt_num(item.get('share_pct'))}%, "
            f"avg_pnl={fmt_num(item.get('avg_pnl'))}"
        )
    lines.append("")


def summarize_trend_short_early_failure_focus(
    trades_df: pd.DataFrame,
    gate_records_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "side" not in work.columns or "market_state_at_entry" not in work.columns:
        return {}

    trend_short = work[
        (work["side"].astype(str) == "SHORT")
        & (work["market_state_at_entry"].astype(str) == "trend")
    ].copy()
    if trend_short.empty:
        return {
            "trend_short_trade_count": 0,
            "trend_short_early_failure_rate": None,
            "trend_short_le_6h_count": 0,
            "trend_short_le_6h_avg_pnl": None,
            "trend_short_gt_6h_count": 0,
            "trend_short_gt_6h_avg_pnl": None,
            "follow_through_primary_reject_count": 0,
            "follow_through_full_reject_count": 0,
        }

    le_6h = trend_short[trend_short["hold_hours"] <= 6].copy()
    gt_6h = trend_short[trend_short["hold_hours"] > 6].copy()
    summary: Dict[str, Any] = {
        "trend_short_trade_count": int(len(trend_short)),
        "trend_short_early_failure_rate": float(trend_short["is_early_failure"].mean() * 100.0),
        "trend_short_le_6h_count": int(len(le_6h)),
        "trend_short_le_6h_avg_pnl": float(pd.to_numeric(le_6h["net_pnl"], errors="coerce").mean()) if len(le_6h) else None,
        "trend_short_gt_6h_count": int(len(gt_6h)),
        "trend_short_gt_6h_avg_pnl": float(pd.to_numeric(gt_6h["net_pnl"], errors="coerce").mean()) if len(gt_6h) else None,
        "follow_through_primary_reject_count": 0,
        "follow_through_full_reject_count": 0,
    }

    if gate_records_df is not None and not gate_records_df.empty:
        gate_work = gate_records_df.copy()
        if "direction" in gate_work.columns:
            gate_work = gate_work[gate_work["direction"].astype(str) == "SHORT"].copy()
        if "market_state" in gate_work.columns:
            gate_work = gate_work[gate_work["market_state"].astype(str) == "trend"].copy()
        if not gate_work.empty:
            primary_series = gate_work.get("reject_reason", pd.Series(index=gate_work.index, dtype=object)).fillna("").astype(str)
            summary["follow_through_primary_reject_count"] = int(primary_series.str.contains("short_follow_through", regex=False).sum())
            exploded = gate_work.get("reject_reasons", pd.Series(index=gate_work.index, dtype=object)).fillna("").astype(str)
            full_count = 0
            for value in exploded.tolist():
                full_count += sum(1 for item in str(value).split("|") if "short_follow_through" in item)
            summary["follow_through_full_reject_count"] = int(full_count)

    return summary


def append_trend_short_early_failure_focus_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Trend Short Early Failure Focus")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  trend_short_trade_count: {int(summary.get('trend_short_trade_count', 0) or 0)}")
    lines.append(f"  trend_short_early_failure_rate: {fmt_num(summary.get('trend_short_early_failure_rate'))}%")
    lines.append(f"  trend_short_<=6h_count: {int(summary.get('trend_short_le_6h_count', 0) or 0)}")
    lines.append(f"  trend_short_<=6h_avg_pnl: {fmt_num(summary.get('trend_short_le_6h_avg_pnl'))}")
    lines.append(f"  trend_short_>6h_count: {int(summary.get('trend_short_gt_6h_count', 0) or 0)}")
    lines.append(f"  trend_short_>6h_avg_pnl: {fmt_num(summary.get('trend_short_gt_6h_avg_pnl'))}")
    lines.append(
        f"  short_follow_through_primary_reject_count: {int(summary.get('follow_through_primary_reject_count', 0) or 0)}"
    )
    lines.append(
        f"  short_follow_through_full_reject_count: {int(summary.get('follow_through_full_reject_count', 0) or 0)}"
    )
    lines.append("")


def summarize_long_trend_chase_focus(
    trades_df: pd.DataFrame,
    gate_records_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "side" not in work.columns or "market_state_at_entry" not in work.columns:
        return {}

    trend_long = work[
        (work["side"].astype(str) == "LONG")
        & (work["market_state_at_entry"].astype(str) == "trend")
    ].copy()
    if trend_long.empty:
        return {
            "trend_long_trade_count": 0,
            "trend_long_win_rate": None,
            "trend_long_net_pnl": 0.0,
            "trend_long_le_6h_count": 0,
            "trend_long_le_6h_avg_pnl": None,
            "trend_long_7_12h_count": 0,
            "trend_long_7_12h_avg_pnl": None,
            "follow_through_primary_reject_count": 0,
            "follow_through_full_reject_count": 0,
        }

    le_6h = trend_long[trend_long["hold_hours"] <= 6].copy()
    from_7_to_12h = trend_long[(trend_long["hold_hours"] > 6) & (trend_long["hold_hours"] <= 12)].copy()
    pnl = pd.to_numeric(trend_long["net_pnl"], errors="coerce").dropna()
    summary: Dict[str, Any] = {
        "trend_long_trade_count": int(len(trend_long)),
        "trend_long_win_rate": float((pnl > 0).mean() * 100.0) if len(pnl) else None,
        "trend_long_net_pnl": float(pnl.sum()) if len(pnl) else 0.0,
        "trend_long_le_6h_count": int(len(le_6h)),
        "trend_long_le_6h_avg_pnl": float(pd.to_numeric(le_6h["net_pnl"], errors="coerce").mean()) if len(le_6h) else None,
        "trend_long_7_12h_count": int(len(from_7_to_12h)),
        "trend_long_7_12h_avg_pnl": float(pd.to_numeric(from_7_to_12h["net_pnl"], errors="coerce").mean()) if len(from_7_to_12h) else None,
        "follow_through_primary_reject_count": 0,
        "follow_through_full_reject_count": 0,
    }

    if gate_records_df is not None and not gate_records_df.empty:
        gate_work = gate_records_df.copy()
        if "direction" in gate_work.columns:
            gate_work = gate_work[gate_work["direction"].astype(str) == "LONG"].copy()
        if "market_state" in gate_work.columns:
            gate_work = gate_work[gate_work["market_state"].astype(str) == "trend"].copy()
        if not gate_work.empty:
            primary_series = gate_work.get("reject_reason", pd.Series(index=gate_work.index, dtype=object)).fillna("").astype(str)
            summary["follow_through_primary_reject_count"] = int(
                primary_series.apply(
                    lambda value: (
                        "long_follow_through" in value
                        or "long_trend_entry_" in value
                        or "long_trend_chase" in value
                    )
                ).sum()
            )
            exploded = gate_work.get("reject_reasons", pd.Series(index=gate_work.index, dtype=object)).fillna("").astype(str)
            full_count = 0
            for value in exploded.tolist():
                full_count += sum(
                    1
                    for item in str(value).split("|")
                    if (
                        "long_follow_through" in item
                        or "long_trend_entry_" in item
                        or "long_trend_chase" in item
                    )
                )
            summary["follow_through_full_reject_count"] = int(full_count)

    return summary


def append_long_trend_chase_focus_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Long Trend Chase Focus")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  trend_long_trade_count: {int(summary.get('trend_long_trade_count', 0) or 0)}")
    lines.append(f"  trend_long_win_rate: {fmt_num(summary.get('trend_long_win_rate'))}%")
    lines.append(f"  trend_long_net_pnl: {fmt_num(summary.get('trend_long_net_pnl'))}")
    lines.append(f"  trend_long_<=6h_count: {int(summary.get('trend_long_le_6h_count', 0) or 0)}")
    lines.append(f"  trend_long_<=6h_avg_pnl: {fmt_num(summary.get('trend_long_le_6h_avg_pnl'))}")
    lines.append(f"  trend_long_7_12h_count: {int(summary.get('trend_long_7_12h_count', 0) or 0)}")
    lines.append(f"  trend_long_7_12h_avg_pnl: {fmt_num(summary.get('trend_long_7_12h_avg_pnl'))}")
    lines.append(
        f"  long_follow_through_primary_reject_count: {int(summary.get('follow_through_primary_reject_count', 0) or 0)}"
    )
    lines.append(
        f"  long_follow_through_full_reject_count: {int(summary.get('follow_through_full_reject_count', 0) or 0)}"
    )
    lines.append("")


def summarize_long_trend_mid_continuation_focus(
    trades_df: pd.DataFrame,
    gate_records_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "side" not in work.columns or "market_state_at_entry" not in work.columns:
        return {}

    trend_long = work[
        (work["side"].astype(str) == "LONG")
        & (work["market_state_at_entry"].astype(str) == "trend")
    ].copy()
    pnl = pd.to_numeric(trend_long.get("net_pnl"), errors="coerce").dropna()
    le_6h = trend_long[trend_long["hold_hours"] <= 6].copy()
    from_7_to_12h = trend_long[(trend_long["hold_hours"] > 6) & (trend_long["hold_hours"] <= 12)].copy()
    from_13_to_24h = trend_long[(trend_long["hold_hours"] > 12) & (trend_long["hold_hours"] <= 24)].copy()
    summary: Dict[str, Any] = {
        "trend_long_trade_count": int(len(trend_long)),
        "trend_long_net_pnl": float(pnl.sum()) if len(pnl) else 0.0,
        "trend_long_avg_pnl": float(pnl.mean()) if len(pnl) else None,
        "trend_long_le_6h_avg_pnl": float(pd.to_numeric(le_6h["net_pnl"], errors="coerce").mean()) if len(le_6h) else None,
        "trend_long_7_12h_count": int(len(from_7_to_12h)),
        "trend_long_7_12h_avg_pnl": float(pd.to_numeric(from_7_to_12h["net_pnl"], errors="coerce").mean()) if len(from_7_to_12h) else None,
        "trend_long_13_24h_count": int(len(from_13_to_24h)),
        "trend_long_13_24h_avg_pnl": float(pd.to_numeric(from_13_to_24h["net_pnl"], errors="coerce").mean()) if len(from_13_to_24h) else None,
        "mid_follow_through_primary_reject_count": 0,
        "mid_follow_through_full_reject_count": 0,
    }

    if gate_records_df is not None and not gate_records_df.empty:
        gate_work = gate_records_df.copy()
        if "direction" in gate_work.columns:
            gate_work = gate_work[gate_work["direction"].astype(str) == "LONG"].copy()
        if "market_state" in gate_work.columns:
            gate_work = gate_work[gate_work["market_state"].astype(str) == "trend"].copy()
        if not gate_work.empty:
            primary_series = gate_work.get("reject_reason", pd.Series(index=gate_work.index, dtype=object)).fillna("").astype(str)
            summary["mid_follow_through_primary_reject_count"] = int(primary_series.str.contains("long_trend_mid_follow_through", regex=False).sum())
            exploded = gate_work.get("reject_reasons", pd.Series(index=gate_work.index, dtype=object)).fillna("").astype(str)
            full_count = 0
            for value in exploded.tolist():
                full_count += sum(1 for item in str(value).split("|") if "long_trend_mid_follow_through" in item)
            summary["mid_follow_through_full_reject_count"] = int(full_count)

    return summary


def append_long_trend_mid_continuation_focus_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Long Trend Mid-Continuation Focus")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  trend_long_trade_count: {int(summary.get('trend_long_trade_count', 0) or 0)}")
    lines.append(f"  trend_long_net_pnl: {fmt_num(summary.get('trend_long_net_pnl'))}")
    lines.append(f"  trend_long_avg_pnl: {fmt_num(summary.get('trend_long_avg_pnl'))}")
    lines.append(f"  trend_long_<=6h_avg_pnl: {fmt_num(summary.get('trend_long_le_6h_avg_pnl'))}")
    lines.append(f"  trend_long_7_12h_count: {int(summary.get('trend_long_7_12h_count', 0) or 0)}")
    lines.append(f"  trend_long_7_12h_avg_pnl: {fmt_num(summary.get('trend_long_7_12h_avg_pnl'))}")
    lines.append(f"  trend_long_13_24h_count: {int(summary.get('trend_long_13_24h_count', 0) or 0)}")
    lines.append(f"  trend_long_13_24h_avg_pnl: {fmt_num(summary.get('trend_long_13_24h_avg_pnl'))}")
    lines.append(
        f"  long_mid_follow_through_primary_reject_count: {int(summary.get('mid_follow_through_primary_reject_count', 0) or 0)}"
    )
    lines.append(
        f"  long_mid_follow_through_full_reject_count: {int(summary.get('mid_follow_through_full_reject_count', 0) or 0)}"
    )
    lines.append("")


def summarize_mixed_state_focus(
    trades_df: pd.DataFrame,
    gate_records_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "market_state_at_entry" not in work.columns:
        return {}

    mixed = work[work["market_state_at_entry"].astype(str) == "mixed"].copy()
    trend = work[work["market_state_at_entry"].astype(str) == "trend"].copy()
    pnl = pd.to_numeric(mixed.get("net_pnl"), errors="coerce").dropna()
    long_group = mixed[mixed.get("side", pd.Series(index=mixed.index, dtype=object)).astype(str) == "LONG"].copy()
    short_group = mixed[mixed.get("side", pd.Series(index=mixed.index, dtype=object)).astype(str) == "SHORT"].copy()
    mixed_low_atr = mixed[mixed.get("atr_regime_label", pd.Series(index=mixed.index, dtype=object)).astype(str) == "low"].copy()
    trend_avg_pnl = float(pd.to_numeric(trend.get("net_pnl"), errors="coerce").mean()) if len(trend) else None
    mixed_avg_pnl = float(pnl.mean()) if len(pnl) else None
    summary: Dict[str, Any] = {
        "mixed_trade_count": int(len(mixed)),
        "mixed_win_rate": float((pnl > 0).mean() * 100.0) if len(pnl) else None,
        "mixed_net_pnl": float(pnl.sum()) if len(pnl) else 0.0,
        "mixed_avg_pnl": mixed_avg_pnl,
        "mixed_early_failure_rate": float(mixed["is_early_failure"].mean() * 100.0) if len(mixed) else None,
        "trend_trade_count": int(len(trend)),
        "trend_avg_pnl": trend_avg_pnl,
        "mixed_vs_trend_avg_pnl_gap": (
            float(mixed_avg_pnl - trend_avg_pnl)
            if mixed_avg_pnl is not None and trend_avg_pnl is not None
            else None
        ),
        "mixed_long_count": int(len(long_group)),
        "mixed_long_net_pnl": float(pd.to_numeric(long_group.get("net_pnl"), errors="coerce").sum()) if len(long_group) else 0.0,
        "mixed_short_count": int(len(short_group)),
        "mixed_short_net_pnl": float(pd.to_numeric(short_group.get("net_pnl"), errors="coerce").sum()) if len(short_group) else 0.0,
        "mixed_low_atr_trade_count": int(len(mixed_low_atr)),
        "mixed_low_atr_net_pnl": float(pd.to_numeric(mixed_low_atr.get("net_pnl"), errors="coerce").sum()) if len(mixed_low_atr) else 0.0,
        "mixed_low_atr_early_failure_rate": float(mixed_low_atr["is_early_failure"].mean() * 100.0) if len(mixed_low_atr) else None,
        "mixed_primary_reject_count_top": {},
        "mixed_full_reject_count_top": {},
        "mixed_long_primary_reject_count": 0,
        "mixed_short_primary_reject_count": 0,
        "mixed_long_full_reject_count": 0,
        "mixed_short_full_reject_count": 0,
        "mixed_takeaway": "mixed remains weaker than trend but is not disabled outright",
    }

    if gate_records_df is None or gate_records_df.empty:
        return summary

    gate_work = gate_records_df.copy()
    if "market_state" in gate_work.columns:
        gate_work = gate_work[gate_work["market_state"].astype(str) == "mixed"].copy()
    if gate_work.empty:
        return summary

    def ignored_reason(reason: str) -> bool:
        return (
            reason in {"", "position_already_open", "balance_depleted"}
            or str(reason).startswith("paused_until_")
        )

    primary = gate_work.copy()
    primary["reject_reason"] = primary.get("reject_reason", pd.Series(index=primary.index, dtype=object)).fillna("").astype(str)
    primary = primary[~primary["reject_reason"].apply(ignored_reason)].copy()
    if not primary.empty:
        summary["mixed_primary_reject_count_top"] = primary["reject_reason"].value_counts().head(5).to_dict()
        if "direction" in primary.columns:
            summary["mixed_long_primary_reject_count"] = int((primary["direction"].astype(str) == "LONG").sum())
            summary["mixed_short_primary_reject_count"] = int((primary["direction"].astype(str) == "SHORT").sum())

    exploded = gate_work.copy()
    exploded["reject_reasons"] = exploded.get("reject_reasons", pd.Series(index=exploded.index, dtype=object)).fillna("").astype(str)
    exploded["reject_reasons"] = exploded["reject_reasons"].apply(lambda value: str(value).split("|"))
    exploded = exploded.explode("reject_reasons")
    exploded["reject_reasons"] = exploded["reject_reasons"].fillna("").astype(str).str.strip()
    exploded = exploded[~exploded["reject_reasons"].apply(ignored_reason)].copy()
    if not exploded.empty:
        summary["mixed_full_reject_count_top"] = exploded["reject_reasons"].value_counts().head(8).to_dict()
        if "direction" in exploded.columns:
            summary["mixed_long_full_reject_count"] = int((exploded["direction"].astype(str) == "LONG").sum())
            summary["mixed_short_full_reject_count"] = int((exploded["direction"].astype(str) == "SHORT").sum())

    if (
        summary.get("mixed_vs_trend_avg_pnl_gap") is not None
        and float(summary["mixed_vs_trend_avg_pnl_gap"]) < 0
    ):
        summary["mixed_takeaway"] = "mixed still underperforms trend and should stay more selective before tradable qualification"
    if (
        summary.get("mixed_low_atr_trade_count", 0) > 0
        and summary.get("mixed_low_atr_early_failure_rate") is not None
        and float(summary["mixed_low_atr_early_failure_rate"]) >= 50.0
    ):
        summary["mixed_takeaway"] += "; low-ATR mixed entries currently look especially fragile"

    return summary


def append_mixed_state_focus_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Mixed State Focus")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  mixed_trade_count: {int(summary.get('mixed_trade_count', 0) or 0)}")
    lines.append(f"  mixed_win_rate: {fmt_num(summary.get('mixed_win_rate'))}%")
    lines.append(f"  mixed_net_pnl: {fmt_num(summary.get('mixed_net_pnl'))}")
    lines.append(f"  mixed_avg_pnl: {fmt_num(summary.get('mixed_avg_pnl'))}")
    lines.append(f"  mixed_early_failure_rate: {fmt_num(summary.get('mixed_early_failure_rate'))}%")
    lines.append(f"  trend_trade_count: {int(summary.get('trend_trade_count', 0) or 0)}")
    lines.append(f"  trend_avg_pnl: {fmt_num(summary.get('trend_avg_pnl'))}")
    lines.append(f"  mixed_vs_trend_avg_pnl_gap: {fmt_num(summary.get('mixed_vs_trend_avg_pnl_gap'))}")
    lines.append(f"  mixed_long_count: {int(summary.get('mixed_long_count', 0) or 0)}")
    lines.append(f"  mixed_long_net_pnl: {fmt_num(summary.get('mixed_long_net_pnl'))}")
    lines.append(f"  mixed_short_count: {int(summary.get('mixed_short_count', 0) or 0)}")
    lines.append(f"  mixed_short_net_pnl: {fmt_num(summary.get('mixed_short_net_pnl'))}")
    lines.append(f"  mixed_low_atr_trade_count: {int(summary.get('mixed_low_atr_trade_count', 0) or 0)}")
    lines.append(f"  mixed_low_atr_net_pnl: {fmt_num(summary.get('mixed_low_atr_net_pnl'))}")
    lines.append(f"  mixed_low_atr_early_failure_rate: {fmt_num(summary.get('mixed_low_atr_early_failure_rate'))}%")
    primary_top = summary.get("mixed_primary_reject_count_top", {})
    primary_text = ", ".join(f"{key}={value}" for key, value in primary_top.items()) if primary_top else "none"
    lines.append(f"  mixed_primary_reject_count_top: {primary_text}")
    full_top = summary.get("mixed_full_reject_count_top", {})
    full_text = ", ".join(f"{key}={value}" for key, value in full_top.items()) if full_top else "none"
    lines.append(f"  mixed_full_reject_count_top: {full_text}")
    lines.append(f"  mixed_long_primary_reject_count: {int(summary.get('mixed_long_primary_reject_count', 0) or 0)}")
    lines.append(f"  mixed_short_primary_reject_count: {int(summary.get('mixed_short_primary_reject_count', 0) or 0)}")
    lines.append(f"  mixed_long_full_reject_count: {int(summary.get('mixed_long_full_reject_count', 0) or 0)}")
    lines.append(f"  mixed_short_full_reject_count: {int(summary.get('mixed_short_full_reject_count', 0) or 0)}")
    lines.append(f"  takeaway: {summary.get('mixed_takeaway') or 'none'}")
    lines.append("")


def summarize_eth_long_quality_focus(
    trades_df: pd.DataFrame,
    gate_records_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "symbol" not in work.columns or "side" not in work.columns:
        return {}

    eth_long = work[
        (work["symbol"].astype(str) == "ETH/USDT:USDT")
        & (work["side"].astype(str) == "LONG")
    ].copy()
    pnl = pd.to_numeric(eth_long.get("net_pnl"), errors="coerce").dropna()
    le_6h = eth_long[eth_long["hold_hours"] <= 6].copy()
    from_7_to_12h = eth_long[(eth_long["hold_hours"] > 6) & (eth_long["hold_hours"] <= 12)].copy()
    summary: Dict[str, Any] = {
        "eth_long_trade_count": int(len(eth_long)),
        "eth_long_win_rate": float((pnl > 0).mean() * 100.0) if len(pnl) else None,
        "eth_long_net_pnl": float(pnl.sum()) if len(pnl) else 0.0,
        "eth_long_profit_factor": (
            float(pnl[pnl > 0].sum()) / float(-pnl[pnl < 0].sum())
        ) if len(pnl) and float(-pnl[pnl < 0].sum()) > 0 else None,
        "eth_long_early_failure_rate": float(eth_long["is_early_failure"].mean() * 100.0) if len(eth_long) else None,
        "eth_long_stop_loss_share": float((eth_long["exit_bucket"].astype(str) == "stop_loss").mean() * 100.0) if len(eth_long) else None,
        "eth_long_le_6h_avg_pnl": float(pd.to_numeric(le_6h.get("net_pnl"), errors="coerce").mean()) if len(le_6h) else None,
        "eth_long_7_12h_avg_pnl": float(pd.to_numeric(from_7_to_12h.get("net_pnl"), errors="coerce").mean()) if len(from_7_to_12h) else None,
        "eth_long_primary_reject_count_top": {},
        "eth_long_full_reject_count_top": {},
    }

    if gate_records_df is None or gate_records_df.empty:
        return summary

    gate_work = gate_records_df.copy()
    if "symbol" in gate_work.columns:
        gate_work = gate_work[gate_work["symbol"].astype(str) == "ETH/USDT:USDT"].copy()
    if "direction" in gate_work.columns:
        gate_work = gate_work[gate_work["direction"].astype(str) == "LONG"].copy()
    if gate_work.empty:
        return summary

    def ignored_reason(reason: str) -> bool:
        return (
            reason in {"", "position_already_open", "balance_depleted"}
            or str(reason).startswith("paused_until_")
        )

    primary = gate_work.copy()
    primary["reject_reason"] = primary.get("reject_reason", pd.Series(index=primary.index, dtype=object)).fillna("").astype(str)
    primary = primary[~primary["reject_reason"].apply(ignored_reason)].copy()
    if not primary.empty:
        summary["eth_long_primary_reject_count_top"] = primary["reject_reason"].value_counts().head(6).to_dict()

    exploded = gate_work.copy()
    exploded["reject_reasons"] = exploded.get("reject_reasons", pd.Series(index=exploded.index, dtype=object)).fillna("").astype(str)
    exploded["reject_reasons"] = exploded["reject_reasons"].apply(lambda value: str(value).split("|"))
    exploded = exploded.explode("reject_reasons")
    exploded["reject_reasons"] = exploded["reject_reasons"].fillna("").astype(str).str.strip()
    exploded = exploded[~exploded["reject_reasons"].apply(ignored_reason)].copy()
    if not exploded.empty:
        summary["eth_long_full_reject_count_top"] = exploded["reject_reasons"].value_counts().head(8).to_dict()

    return summary


def append_eth_long_quality_focus_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("ETH Long Quality Focus")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  eth_long_trade_count: {int(summary.get('eth_long_trade_count', 0) or 0)}")
    lines.append(f"  eth_long_win_rate: {fmt_num(summary.get('eth_long_win_rate'))}%")
    lines.append(f"  eth_long_net_pnl: {fmt_num(summary.get('eth_long_net_pnl'))}")
    lines.append(f"  eth_long_profit_factor: {fmt_num(summary.get('eth_long_profit_factor'))}")
    lines.append(f"  eth_long_early_failure_rate: {fmt_num(summary.get('eth_long_early_failure_rate'))}%")
    lines.append(f"  eth_long_stop_loss_share: {fmt_num(summary.get('eth_long_stop_loss_share'))}%")
    lines.append(f"  eth_long_<=6h_avg_pnl: {fmt_num(summary.get('eth_long_le_6h_avg_pnl'))}")
    lines.append(f"  eth_long_7_12h_avg_pnl: {fmt_num(summary.get('eth_long_7_12h_avg_pnl'))}")
    primary_top = summary.get("eth_long_primary_reject_count_top", {})
    primary_text = ", ".join(f"{key}={value}" for key, value in primary_top.items()) if primary_top else "none"
    lines.append(f"  eth_long_primary_reject_count_top: {primary_text}")
    full_top = summary.get("eth_long_full_reject_count_top", {})
    full_text = ", ".join(f"{key}={value}" for key, value in full_top.items()) if full_top else "none"
    lines.append(f"  eth_long_full_reject_count_top: {full_text}")
    lines.append("")


def summarize_btc_long_concentration_focus(
    trades_df: pd.DataFrame,
    gate_records_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "symbol" not in work.columns or "side" not in work.columns:
        return {}

    btc_long = work[
        (work["symbol"].astype(str) == "BTC/USDT:USDT")
        & (work["side"].astype(str) == "LONG")
    ].copy()
    pnl = pd.to_numeric(btc_long.get("net_pnl"), errors="coerce").dropna()
    wins = pnl[pnl > 0].sort_values(ascending=False)
    net_pnl = float(pnl.sum()) if len(pnl) else 0.0
    summary: Dict[str, Any] = {
        "btc_long_trade_count": int(len(btc_long)),
        "btc_long_net_pnl": net_pnl,
        "btc_long_profit_factor": profit_factor_from_pnl(pnl),
        "btc_long_early_failure_rate": float(btc_long["is_early_failure"].mean() * 100.0) if len(btc_long) else None,
        "btc_long_stop_loss_share": float((btc_long["exit_bucket"].astype(str) == "stop_loss").mean() * 100.0) if len(btc_long) else None,
        "btc_long_avg_pnl_per_trade": float(pnl.mean()) if len(pnl) else None,
        "btc_long_median_pnl_per_trade": float(pnl.median()) if len(pnl) else None,
        "btc_long_top_1_trade_share_of_net_pnl": (
            float(wins.head(1).sum() / net_pnl * 100.0) if net_pnl > 0 and len(wins) else None
        ),
        "btc_long_top_3_trade_share_of_net_pnl": (
            float(wins.head(3).sum() / net_pnl * 100.0) if net_pnl > 0 and len(wins) else None
        ),
        "btc_long_primary_reject_count_top": {},
        "btc_long_full_reject_count_top": {},
    }

    if gate_records_df is None or gate_records_df.empty:
        return summary

    gate_work = gate_records_df.copy()
    if "symbol" in gate_work.columns:
        gate_work = gate_work[gate_work["symbol"].astype(str) == "BTC/USDT:USDT"].copy()
    if "direction" in gate_work.columns:
        gate_work = gate_work[gate_work["direction"].astype(str) == "LONG"].copy()
    if gate_work.empty:
        return summary

    def ignored_reason(reason: str) -> bool:
        return (
            reason in {"", "position_already_open", "balance_depleted"}
            or str(reason).startswith("paused_until_")
        )

    primary = gate_work.copy()
    primary["reject_reason"] = primary.get("reject_reason", pd.Series(index=primary.index, dtype=object)).fillna("").astype(str)
    primary = primary[~primary["reject_reason"].apply(ignored_reason)].copy()
    if not primary.empty:
        summary["btc_long_primary_reject_count_top"] = primary["reject_reason"].value_counts().head(6).to_dict()

    exploded = gate_work.copy()
    exploded["reject_reasons"] = exploded.get("reject_reasons", pd.Series(index=exploded.index, dtype=object)).fillna("").astype(str)
    exploded["reject_reasons"] = exploded["reject_reasons"].apply(lambda value: str(value).split("|"))
    exploded = exploded.explode("reject_reasons")
    exploded["reject_reasons"] = exploded["reject_reasons"].fillna("").astype(str).str.strip()
    exploded = exploded[~exploded["reject_reasons"].apply(ignored_reason)].copy()
    if not exploded.empty:
        summary["btc_long_full_reject_count_top"] = exploded["reject_reasons"].value_counts().head(8).to_dict()

    return summary


def append_btc_long_concentration_focus_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("BTC Long Concentration Focus")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  btc_long_trade_count: {int(summary.get('btc_long_trade_count', 0) or 0)}")
    lines.append(f"  btc_long_net_pnl: {fmt_num(summary.get('btc_long_net_pnl'))}")
    lines.append(f"  btc_long_profit_factor: {fmt_num(summary.get('btc_long_profit_factor'))}")
    lines.append(f"  btc_long_early_failure_rate: {fmt_num(summary.get('btc_long_early_failure_rate'))}%")
    lines.append(f"  btc_long_stop_loss_share: {fmt_num(summary.get('btc_long_stop_loss_share'))}%")
    lines.append(f"  btc_long_avg_pnl_per_trade: {fmt_num(summary.get('btc_long_avg_pnl_per_trade'))}")
    lines.append(f"  btc_long_median_pnl_per_trade: {fmt_num(summary.get('btc_long_median_pnl_per_trade'))}")
    lines.append(
        f"  btc_long_top_1_trade_share_of_net_pnl: {fmt_num(summary.get('btc_long_top_1_trade_share_of_net_pnl'))}%"
    )
    lines.append(
        f"  btc_long_top_3_trade_share_of_net_pnl: {fmt_num(summary.get('btc_long_top_3_trade_share_of_net_pnl'))}%"
    )
    primary_top = summary.get("btc_long_primary_reject_count_top", {})
    primary_text = ", ".join(f"{key}={value}" for key, value in primary_top.items()) if primary_top else "none"
    lines.append(f"  btc_long_primary_reject_count_top: {primary_text}")
    full_top = summary.get("btc_long_full_reject_count_top", {})
    full_text = ", ".join(f"{key}={value}" for key, value in full_top.items()) if full_top else "none"
    lines.append(f"  btc_long_full_reject_count_top: {full_text}")
    lines.append("")


def summarize_eth_long_gate_impact_review(
    gate_records_df: Optional[pd.DataFrame] = None,
    eth_long_gate_audit_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    if gate_records_df is None or gate_records_df.empty:
        return {}

    gate_work = gate_records_df.copy()
    if "symbol" in gate_work.columns:
        gate_work = gate_work[gate_work["symbol"].astype(str) == "ETH/USDT:USDT"].copy()
    if "direction" in gate_work.columns:
        gate_work = gate_work[gate_work["direction"].astype(str) == "LONG"].copy()
    if gate_work.empty:
        return {}

    kept = gate_work[gate_work.get("trade_executed", pd.Series(index=gate_work.index, dtype=bool)).astype(bool)].copy()
    blocked = gate_work[
        gate_work.get("reject_reason", pd.Series(index=gate_work.index, dtype=object)).fillna("").astype(str)
        == "eth_long_continuation_not_clean_enough"
    ].copy()

    def avg_numeric(group: pd.DataFrame, column: str) -> Optional[float]:
        values = pd.to_numeric(group.get(column), errors="coerce").dropna()
        return float(values.mean()) if len(values) else None

    def avg_follow_support(group: pd.DataFrame) -> Optional[float]:
        if group.empty:
            return None
        confirmed = pd.to_numeric(group.get("long_follow_through_confirmed"), errors="coerce").fillna(0.0)
        mid_active = pd.to_numeric(group.get("long_mid_follow_through_active"), errors="coerce").fillna(0.0)
        return float((confirmed + mid_active).mean())

    summary: Dict[str, Any] = {
        "kept_eth_long_count": int(len(kept)),
        "blocked_eth_long_count_by_new_gate": int(len(blocked)),
        "kept_eth_long_avg_score": avg_numeric(kept, "signal_score"),
        "blocked_eth_long_avg_score": avg_numeric(blocked, "signal_score"),
        "kept_eth_long_avg_continuation": avg_numeric(kept, "selected_continuation_quality_score"),
        "blocked_eth_long_avg_continuation": avg_numeric(blocked, "selected_continuation_quality_score"),
        "kept_eth_long_avg_warning_count": avg_numeric(kept, "selected_warning_count"),
        "blocked_eth_long_avg_warning_count": avg_numeric(blocked, "selected_warning_count"),
        "kept_eth_long_avg_follow_through_support": avg_follow_support(kept),
        "blocked_eth_long_avg_follow_through_support": avg_follow_support(blocked),
        "blocked_eth_long_avg_breakout": avg_numeric(blocked, "selected_breakout_quality_score"),
        "blocked_eth_long_avg_clean_trend_alignment": avg_numeric(blocked, "selected_clean_trend_alignment"),
    }

    audit_work = prepare_trade_analysis(eth_long_gate_audit_df if eth_long_gate_audit_df is not None else pd.DataFrame())
    if not audit_work.empty and "audit_block_reason" in audit_work.columns:
        audit_work = audit_work[audit_work["audit_block_reason"].astype(str) == "eth_long_continuation_not_clean_enough"].copy()
    if audit_work.empty:
        summary.update(
            {
                "blocked_eth_long_hypothetical_count": 0,
                "blocked_eth_long_hypothetical_net_pnl": 0.0,
                "blocked_eth_long_hypothetical_profit_factor": None,
                "blocked_eth_long_hypothetical_early_failure_rate": None,
            }
        )
    else:
        pnl = pd.to_numeric(audit_work.get("net_pnl"), errors="coerce").dropna()
        summary.update(
            {
                "blocked_eth_long_hypothetical_count": int(len(audit_work)),
                "blocked_eth_long_hypothetical_net_pnl": float(pnl.sum()) if len(pnl) else 0.0,
                "blocked_eth_long_hypothetical_profit_factor": profit_factor_from_pnl(pnl),
                "blocked_eth_long_hypothetical_early_failure_rate": float(audit_work["is_early_failure"].mean() * 100.0),
            }
        )

    blocked_count = int(summary.get("blocked_eth_long_count_by_new_gate", 0) or 0)
    kept_warning = summary.get("kept_eth_long_avg_warning_count")
    blocked_warning = summary.get("blocked_eth_long_avg_warning_count")
    kept_cont = summary.get("kept_eth_long_avg_continuation")
    blocked_cont = summary.get("blocked_eth_long_avg_continuation")
    blocked_hyp_net = float(summary.get("blocked_eth_long_hypothetical_net_pnl", 0.0) or 0.0)
    blocked_hyp_pf = summary.get("blocked_eth_long_hypothetical_profit_factor")
    blocked_hyp_early = summary.get("blocked_eth_long_hypothetical_early_failure_rate")
    if blocked_count == 0:
        takeaway = "new ETH long cleanliness gate did not block any trade in the current sample"
    elif (
        int(summary.get("blocked_eth_long_hypothetical_count", 0) or 0) >= 5
        and blocked_hyp_net < 0
        and blocked_hyp_pf is not None
        and float(blocked_hyp_pf) < 0.8
        and blocked_hyp_early is not None
        and float(blocked_hyp_early) >= 55.0
    ):
        takeaway = "blocked ETH longs still score well on raw features, but their hypothetical forward performance is poor; this looks more like a real hidden-failure cluster than a lucky short window"
    elif blocked_hyp_net < 0 and (blocked_warning or 0) >= (kept_warning or 0) and (blocked_cont or 0) <= (kept_cont or 0):
        takeaway = "blocked ETH longs look structurally dirtier than kept trades; the v3.6 gate looks more like a real quality filter than a lucky short window"
    else:
        takeaway = "blocked ETH longs do not look clearly worse on every metric yet; sample size still deserves caution"
    summary["simple_takeaway"] = takeaway
    return summary


def append_eth_long_gate_impact_review_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("ETH Long Gate Impact Review")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  kept_eth_long_count: {int(summary.get('kept_eth_long_count', 0) or 0)}")
    lines.append(f"  blocked_eth_long_count_by_new_gate: {int(summary.get('blocked_eth_long_count_by_new_gate', 0) or 0)}")
    lines.append(f"  kept_eth_long_avg_score: {fmt_num(summary.get('kept_eth_long_avg_score'))}")
    lines.append(f"  blocked_eth_long_avg_score: {fmt_num(summary.get('blocked_eth_long_avg_score'))}")
    lines.append(f"  kept_eth_long_avg_continuation: {fmt_num(summary.get('kept_eth_long_avg_continuation'))}")
    lines.append(f"  blocked_eth_long_avg_continuation: {fmt_num(summary.get('blocked_eth_long_avg_continuation'))}")
    lines.append(f"  kept_eth_long_avg_warning_count: {fmt_num(summary.get('kept_eth_long_avg_warning_count'))}")
    lines.append(f"  blocked_eth_long_avg_warning_count: {fmt_num(summary.get('blocked_eth_long_avg_warning_count'))}")
    lines.append(f"  kept_eth_long_avg_follow_through_support: {fmt_num(summary.get('kept_eth_long_avg_follow_through_support'))}")
    lines.append(f"  blocked_eth_long_avg_follow_through_support: {fmt_num(summary.get('blocked_eth_long_avg_follow_through_support'))}")
    lines.append(f"  blocked_eth_long_hypothetical_count: {int(summary.get('blocked_eth_long_hypothetical_count', 0) or 0)}")
    lines.append(f"  blocked_eth_long_hypothetical_net_pnl: {fmt_num(summary.get('blocked_eth_long_hypothetical_net_pnl'))}")
    lines.append(f"  blocked_eth_long_hypothetical_profit_factor: {fmt_num(summary.get('blocked_eth_long_hypothetical_profit_factor'))}")
    lines.append(f"  blocked_eth_long_hypothetical_early_failure_rate: {fmt_num(summary.get('blocked_eth_long_hypothetical_early_failure_rate'))}%")
    lines.append(f"  simple_takeaway: {summary.get('simple_takeaway') or 'none'}")
    lines.append("")


def summarize_active_book_distribution_review(
    trades_df: pd.DataFrame,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "symbol" not in work.columns or "side" not in work.columns:
        return {}

    active_sides: List[Tuple[str, str]] = []
    for spec in enabled_symbol_specs():
        policy = symbol_policy_for_spec(spec)
        if not policy["enable_trading"] or policy["observer_only"]:
            continue
        if policy["allow_long"]:
            active_sides.append((str(spec["symbol"]), "LONG"))
        if policy["allow_short"]:
            active_sides.append((str(spec["symbol"]), "SHORT"))

    summary: Dict[str, Any] = {"sides": {}, "active_side_order": active_sides}

    def summarize_group(group: pd.DataFrame) -> Dict[str, Any]:
        pnl = pd.to_numeric(group.get("net_pnl"), errors="coerce").dropna()
        if len(pnl) == 0:
            return {
                "trade_count": 0,
                "win_rate": None,
                "net_pnl": 0.0,
                "profit_factor": None,
                "avg_pnl_per_trade": None,
                "median_pnl_per_trade": None,
                "avg_win": None,
                "avg_loss": None,
                "largest_win": None,
                "largest_loss": None,
                "top_1_trade_share_of_net_pnl": None,
                "top_3_trades_share_of_net_pnl": None,
            }

        wins = pnl[pnl > 0].sort_values(ascending=False)
        losses = pnl[pnl < 0].sort_values()
        net_pnl = float(pnl.sum())
        top_1_share = None
        top_3_share = None
        if net_pnl > 0 and len(wins) > 0:
            top_1_share = float(wins.head(1).sum() / net_pnl * 100.0)
            top_3_share = float(wins.head(3).sum() / net_pnl * 100.0)

        return {
            "trade_count": int(len(group)),
            "win_rate": float((pnl > 0).mean() * 100.0),
            "net_pnl": net_pnl,
            "profit_factor": profit_factor_from_pnl(pnl),
            "avg_pnl_per_trade": float(pnl.mean()),
            "median_pnl_per_trade": float(pnl.median()),
            "avg_win": float(wins.mean()) if len(wins) else None,
            "avg_loss": float(losses.mean()) if len(losses) else None,
            "largest_win": float(wins.max()) if len(wins) else None,
            "largest_loss": float(losses.min()) if len(losses) else None,
            "top_1_trade_share_of_net_pnl": top_1_share,
            "top_3_trades_share_of_net_pnl": top_3_share,
        }

    active_book_groups: List[pd.DataFrame] = []
    for symbol, side in active_sides:
        group = work[
            (work["symbol"].astype(str) == symbol)
            & (work["side"].astype(str) == side)
        ].copy()
        summary["sides"][(symbol, side)] = summarize_group(group)
        if not group.empty:
            active_book_groups.append(group)

    active_book = pd.concat(active_book_groups, ignore_index=True, sort=False) if active_book_groups else pd.DataFrame()
    active_book_pnl = pd.to_numeric(active_book.get("net_pnl"), errors="coerce").dropna()
    active_book_wins = active_book_pnl[active_book_pnl > 0].sort_values(ascending=False)
    active_book_net = float(active_book_pnl.sum()) if len(active_book_pnl) else 0.0
    summary["total_active_book_top_3_trade_share"] = (
        float(active_book_wins.head(3).sum() / active_book_net * 100.0)
        if active_book_net > 0 and len(active_book_wins) > 0
        else None
    )
    summary["total_active_book_top_5_trade_share"] = (
        float(active_book_wins.head(5).sum() / active_book_net * 100.0)
        if active_book_net > 0 and len(active_book_wins) > 0
        else None
    )
    return summary


def append_active_book_distribution_review_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Active Book Distribution Review")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    for symbol, side in summary.get("active_side_order", []):
        item = summary.get("sides", {}).get((symbol, side), {})
        lines.append(
            f"  {symbol} {side}: trade_count={int(item.get('trade_count', 0) or 0)}, "
            f"win_rate={fmt_num(item.get('win_rate'))}%, "
            f"net_pnl={fmt_num(item.get('net_pnl'))}, "
            f"profit_factor={fmt_num(item.get('profit_factor'))}, "
            f"avg_pnl_per_trade={fmt_num(item.get('avg_pnl_per_trade'))}, "
            f"median_pnl_per_trade={fmt_num(item.get('median_pnl_per_trade'))}, "
            f"avg_win={fmt_num(item.get('avg_win'))}, "
            f"avg_loss={fmt_num(item.get('avg_loss'))}, "
            f"largest_win={fmt_num(item.get('largest_win'))}, "
            f"largest_loss={fmt_num(item.get('largest_loss'))}, "
            f"top_1_trade_share_of_net_pnl={fmt_num(item.get('top_1_trade_share_of_net_pnl'))}%, "
            f"top_3_trades_share_of_net_pnl={fmt_num(item.get('top_3_trades_share_of_net_pnl'))}%"
        )
    lines.append(f"  total_active_book_top_3_trade_share: {fmt_num(summary.get('total_active_book_top_3_trade_share'))}%")
    lines.append(f"  total_active_book_top_5_trade_share: {fmt_num(summary.get('total_active_book_top_5_trade_share'))}%")
    lines.append("")


def summarize_active_book_stability_takeaway(
    distribution_summary: Dict[str, Any],
) -> Dict[str, Any]:
    if not distribution_summary:
        return {}

    items = []
    for symbol, side in distribution_summary.get("active_side_order", []):
        item = distribution_summary.get("sides", {}).get((symbol, side), {})
        if int(item.get("trade_count", 0) or 0) <= 0:
            continue
        items.append(((symbol, side), item))

    if not items:
        return {}

    cleanest = max(
        items,
        key=lambda pair: (
            -999999 if pair[1].get("profit_factor") is None else float(pair[1]["profit_factor"]),
            -999999 if pair[1].get("win_rate") is None else float(pair[1]["win_rate"]),
            999999 if pair[1].get("top_3_trades_share_of_net_pnl") is None else -float(pair[1]["top_3_trades_share_of_net_pnl"]),
        ),
    )
    most_concentrated = max(
        items,
        key=lambda pair: (-999999 if pair[1].get("top_3_trades_share_of_net_pnl") is None else float(pair[1]["top_3_trades_share_of_net_pnl"])),
    )

    total_top_3 = distribution_summary.get("total_active_book_top_3_trade_share")
    side_pf_ok = all(
        item.get("profit_factor") is not None and float(item.get("profit_factor")) >= 1.2
        for _, item in items
    )
    if total_top_3 is not None and float(total_top_3) <= 70.0 and side_pf_ok:
        overall = "current active book looks fairly balanced and no longer depends excessively on a handful of winners"
    elif total_top_3 is not None and float(total_top_3) <= 100.0 and side_pf_ok:
        overall = "current active book is healthier than before, but it still leans on a moderate concentration of larger winners"
    else:
        overall = "current active book is still too concentrated in a few winners to call it fully stable yet"

    return {
        "cleanest_active_side": f"{cleanest[0][0]} {cleanest[0][1]}",
        "most_large_winner_dependent_side": f"{most_concentrated[0][0]} {most_concentrated[0][1]}",
        "overall_balance_assessment": overall,
    }


def current_active_tradable_sides() -> List[Tuple[str, str]]:
    active_sides: List[Tuple[str, str]] = []
    for spec in enabled_symbol_specs():
        policy = symbol_policy_for_spec(spec)
        if not policy["enable_trading"] or policy["observer_only"]:
            continue
        if policy["allow_long"]:
            active_sides.append((str(spec["symbol"]), "LONG"))
        if policy["allow_short"]:
            active_sides.append((str(spec["symbol"]), "SHORT"))
    return active_sides


def compact_symbol_label(symbol: str) -> str:
    return str(symbol).split("/")[0]


def active_book_label(active_sides: Optional[List[Tuple[str, str]]] = None) -> str:
    active_sides = active_sides if active_sides is not None else current_active_tradable_sides()
    labels = [f"{compact_symbol_label(symbol)}_{side}" for symbol, side in active_sides]
    return " / ".join(labels) if labels else "none"


def summarize_system_stage_scope_guardrails() -> Dict[str, Any]:
    active_book = active_book_label()
    current_stage_label = "observation_system_maturing"
    current_primary_drivers = "policy + subset cleanliness + active book structure"
    current_auxiliary_layers = "score / quality / ATR risk leadership / realtime / news / semi_auto_execution_plan"
    currently_not_recommended = (
        "reopen_SOL / reopen_ETH_short / auto_execution / expand_symbols / complex_capital_allocation"
    )
    next_priority = "continued observation / factor freshness / execution plan readiness"
    scope_guardrail = (
        "continue observing the current active book; do not reopen SOL, reopen ETH short, "
        "expand symbols, or enable auto-execution / complex allocation yet"
    )
    return {
        "current_stage_label": current_stage_label,
        "active_tradable_book": active_book,
        "current_primary_drivers": current_primary_drivers,
        "current_auxiliary_layers": current_auxiliary_layers,
        "currently_not_recommended": currently_not_recommended,
        "next_priority": next_priority,
        "scope_guardrail": scope_guardrail,
    }


def append_system_stage_scope_guardrails_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("System Stage & Scope Guardrails")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  current_stage_label: {summary.get('current_stage_label') or 'none'}")
    lines.append(f"  active_tradable_book: {summary.get('active_tradable_book') or 'none'}")
    lines.append(f"  current_primary_drivers: {summary.get('current_primary_drivers') or 'none'}")
    lines.append(f"  current_auxiliary_layers: {summary.get('current_auxiliary_layers') or 'none'}")
    lines.append(f"  currently_not_recommended: {summary.get('currently_not_recommended') or 'none'}")
    lines.append(f"  next_priority: {summary.get('next_priority') or 'none'}")
    lines.append("")


def sort_for_factor_monitor(work: pd.DataFrame) -> pd.DataFrame:
    if work.empty:
        return work.copy()

    sorted_work = work.copy()
    time_col = None
    for candidate in ["exit_time", "entry_time", "time"]:
        if candidate in sorted_work.columns:
            parsed = pd.to_datetime(sorted_work[candidate], utc=True, errors="coerce")
            if parsed.notna().any():
                sorted_work["_factor_monitor_time"] = parsed
                time_col = "_factor_monitor_time"
                break

    if time_col is None:
        sorted_work["_factor_monitor_time"] = np.arange(len(sorted_work), dtype=float)

    sorted_work = sorted_work.sort_values("_factor_monitor_time").reset_index(drop=True)
    return sorted_work


def split_factor_monitor_windows(work: pd.DataFrame) -> Tuple[pd.DataFrame, pd.DataFrame]:
    sorted_work = sort_for_factor_monitor(work)
    if len(sorted_work) < 8:
        return sorted_work.iloc[0:0].copy(), sorted_work.copy()

    split_idx = max(1, len(sorted_work) // 2)
    earlier = sorted_work.iloc[:split_idx].copy()
    recent = sorted_work.iloc[split_idx:].copy()
    return earlier, recent


def summarize_label_group_for_factor(work: pd.DataFrame, label: str) -> Dict[str, Optional[float]]:
    group = work[work["entry_quality_label"].astype(str) == label].copy()
    return summarize_trade_subset_stats(group)


def summarize_score_bucket_group_for_factor(work: pd.DataFrame, bucket: str) -> Dict[str, Optional[float]]:
    group = work[work["score_bucket"].astype(str) == bucket].copy()
    return summarize_trade_subset_stats(group)


def classify_recent_freshness(
    earlier_metric: Optional[float],
    recent_metric: Optional[float],
    positive_is_good: bool = True,
) -> str:
    if earlier_metric is None or recent_metric is None:
        return "unstable_recently"

    earlier_value = float(earlier_metric)
    recent_value = float(recent_metric)
    if positive_is_good:
        if recent_value > 0 and (earlier_value <= 0 or recent_value >= earlier_value * 0.7):
            return "stable_recently"
        if earlier_value > 0 and recent_value <= 0:
            return "weakening_recently"
    else:
        if recent_value < 0 and (earlier_value >= 0 or abs(recent_value) >= abs(earlier_value) * 0.7):
            return "stable_recently"
        if earlier_value < 0 and recent_value >= 0:
            return "weakening_recently"
    return "unstable_recently"


def factor_monitor_recommendation(
    effectiveness: str,
    freshness: str,
    prefer_narrow_gate: bool = False,
) -> str:
    if effectiveness == "effective" and freshness == "stable_recently":
        return "keep_as_is"
    if effectiveness == "likely_noisy":
        return "replace_candidate"
    if effectiveness == "weakening":
        return "narrow_gate_candidate" if prefer_narrow_gate else "downgrade_to_warning"
    if effectiveness == "unclear":
        return "needs_more_observation"
    return "needs_more_observation"


def summarize_factor_effectiveness_freshness_monitor(
    trades_df: pd.DataFrame,
    gate_records_df: Optional[pd.DataFrame] = None,
    eth_long_gate_audit_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty:
        return {
            "factors": {},
            "status": "stable",
            "top_factor_issue": "none",
        }

    factors: Dict[str, Dict[str, str]] = {}
    active_sides = current_active_tradable_sides()
    earlier_work, recent_work = split_factor_monitor_windows(work)

    # Signal score bucket monitor
    bucket_70 = summarize_score_bucket_group_for_factor(work, "70-79")
    bucket_80 = summarize_score_bucket_group_for_factor(work, "80+")
    bucket_delta = None
    if bucket_70.get("avg_pnl") is not None and bucket_80.get("avg_pnl") is not None:
        bucket_delta = float(bucket_80["avg_pnl"]) - float(bucket_70["avg_pnl"])

    if int(bucket_70.get("count", 0) or 0) < 3 or int(bucket_80.get("count", 0) or 0) < 3:
        score_effectiveness = "unclear"
    elif bucket_80.get("avg_pnl") is not None and bucket_70.get("avg_pnl") is not None:
        if float(bucket_80["avg_pnl"]) > float(bucket_70["avg_pnl"]) * 1.15:
            score_effectiveness = "effective"
        elif float(bucket_80["avg_pnl"]) < float(bucket_70["avg_pnl"]) * 0.9:
            score_effectiveness = "likely_noisy"
        else:
            score_effectiveness = "weakening"
    else:
        score_effectiveness = "unclear"

    earlier_70 = summarize_score_bucket_group_for_factor(earlier_work, "70-79")
    earlier_80 = summarize_score_bucket_group_for_factor(earlier_work, "80+")
    recent_70 = summarize_score_bucket_group_for_factor(recent_work, "70-79")
    recent_80 = summarize_score_bucket_group_for_factor(recent_work, "80+")
    earlier_delta = None
    recent_delta = None
    if earlier_70.get("avg_pnl") is not None and earlier_80.get("avg_pnl") is not None:
        earlier_delta = float(earlier_80["avg_pnl"]) - float(earlier_70["avg_pnl"])
    if recent_70.get("avg_pnl") is not None and recent_80.get("avg_pnl") is not None:
        recent_delta = float(recent_80["avg_pnl"]) - float(recent_70["avg_pnl"])
    score_freshness = classify_recent_freshness(earlier_delta, recent_delta, positive_is_good=True)

    active_side_score_deltas: Dict[Tuple[str, str], float] = {}
    for symbol, side in active_sides:
        side_group = work[(work["symbol"].astype(str) == symbol) & (work["side"].astype(str) == side)].copy()
        side_70 = summarize_score_bucket_group_for_factor(side_group, "70-79")
        side_80 = summarize_score_bucket_group_for_factor(side_group, "80+")
        if int(side_70.get("count", 0) or 0) >= 2 and int(side_80.get("count", 0) or 0) >= 2:
            if side_70.get("avg_pnl") is not None and side_80.get("avg_pnl") is not None:
                active_side_score_deltas[(symbol, side)] = float(side_80["avg_pnl"]) - float(side_70["avg_pnl"])

    if ("ETH/USDT:USDT", "LONG") in active_side_score_deltas and active_side_score_deltas[("ETH/USDT:USDT", "LONG")] < 0:
        score_subset = "weak_on_eth_long"
    elif ("BTC/USDT:USDT", "LONG") in active_side_score_deltas and active_side_score_deltas[("BTC/USDT:USDT", "LONG")] < 0:
        score_subset = "weak_on_btc_long"
    elif len([delta for delta in active_side_score_deltas.values() if delta > 0]) == 1 and len(active_side_score_deltas) >= 2:
        score_subset = "only_effective_on_active_book_subset"
    elif score_effectiveness == "effective":
        score_subset = "globally_ok"
    else:
        score_subset = "only_effective_on_active_book_subset" if active_side_score_deltas else "globally_ok"

    factors["signal_score_bucket"] = {
        "label": "Signal Score Bucket",
        "effectiveness": score_effectiveness,
        "freshness": score_freshness,
        "subset_validity": score_subset,
        "recommendation": factor_monitor_recommendation(score_effectiveness, score_freshness, prefer_narrow_gate=False),
        "note": (
            f"80+ avg pnl={fmt_num(bucket_80.get('avg_pnl'))} vs 70-79={fmt_num(bucket_70.get('avg_pnl'))}"
            if bucket_delta is not None
            else "score bucket separation is still sample-limited"
        ),
    }

    # Entry quality stack monitor
    strong_summary = summarize_label_group_for_factor(work, "strong")
    acceptable_summary = summarize_label_group_for_factor(work, "acceptable")
    weak_summary = summarize_label_group_for_factor(work, "weak")
    strong_pf = strong_summary.get("profit_factor")
    acceptable_pf = acceptable_summary.get("profit_factor")
    strong_ef = strong_summary.get("early_failure_rate")
    acceptable_ef = acceptable_summary.get("early_failure_rate")

    if int(strong_summary.get("count", 0) or 0) < 3 or int(acceptable_summary.get("count", 0) or 0) < 3:
        quality_effectiveness = "unclear"
    elif (
        strong_pf is not None
        and acceptable_pf is not None
        and strong_ef is not None
        and acceptable_ef is not None
        and float(strong_pf) > float(acceptable_pf)
        and float(strong_ef) <= float(acceptable_ef)
    ):
        quality_effectiveness = "effective"
    elif (
        strong_pf is not None
        and acceptable_pf is not None
        and float(strong_pf) < float(acceptable_pf)
    ) and (
        strong_ef is not None
        and acceptable_ef is not None
        and float(strong_ef) > float(acceptable_ef)
    ):
        quality_effectiveness = "likely_noisy"
    else:
        quality_effectiveness = "weakening"

    earlier_strong = summarize_label_group_for_factor(earlier_work, "strong")
    earlier_acceptable = summarize_label_group_for_factor(earlier_work, "acceptable")
    recent_strong = summarize_label_group_for_factor(recent_work, "strong")
    recent_acceptable = summarize_label_group_for_factor(recent_work, "acceptable")
    earlier_quality_delta = None
    recent_quality_delta = None
    if earlier_strong.get("avg_pnl") is not None and earlier_acceptable.get("avg_pnl") is not None:
        earlier_quality_delta = float(earlier_strong["avg_pnl"]) - float(earlier_acceptable["avg_pnl"])
    if recent_strong.get("avg_pnl") is not None and recent_acceptable.get("avg_pnl") is not None:
        recent_quality_delta = float(recent_strong["avg_pnl"]) - float(recent_acceptable["avg_pnl"])
    quality_freshness = classify_recent_freshness(earlier_quality_delta, recent_quality_delta, positive_is_good=True)

    quality_subset = "globally_ok"
    active_side_quality_deltas: Dict[Tuple[str, str], float] = {}
    for symbol, side in active_sides:
        side_group = work[(work["symbol"].astype(str) == symbol) & (work["side"].astype(str) == side)].copy()
        side_strong = summarize_label_group_for_factor(side_group, "strong")
        side_acceptable = summarize_label_group_for_factor(side_group, "acceptable")
        if int(side_strong.get("count", 0) or 0) >= 2 and int(side_acceptable.get("count", 0) or 0) >= 2:
            if side_strong.get("avg_pnl") is not None and side_acceptable.get("avg_pnl") is not None:
                active_side_quality_deltas[(symbol, side)] = float(side_strong["avg_pnl"]) - float(side_acceptable["avg_pnl"])

    if ("ETH/USDT:USDT", "LONG") in active_side_quality_deltas and active_side_quality_deltas[("ETH/USDT:USDT", "LONG")] < 0:
        quality_subset = "weak_on_eth_long"
    elif ("BTC/USDT:USDT", "LONG") in active_side_quality_deltas and active_side_quality_deltas[("BTC/USDT:USDT", "LONG")] < 0:
        quality_subset = "weak_on_btc_long"
    elif len([delta for delta in active_side_quality_deltas.values() if delta > 0]) == 1 and len(active_side_quality_deltas) >= 2:
        quality_subset = "only_effective_on_active_book_subset"

    factors["entry_quality_stack"] = {
        "label": "Entry Quality Stack",
        "effectiveness": quality_effectiveness,
        "freshness": quality_freshness,
        "subset_validity": quality_subset,
        "recommendation": factor_monitor_recommendation(quality_effectiveness, quality_freshness, prefer_narrow_gate=False),
        "note": (
            f"strong pf={fmt_num(strong_pf)} vs acceptable pf={fmt_num(acceptable_pf)}, "
            f"strong early_failure={fmt_num(strong_ef)}% vs acceptable={fmt_num(acceptable_ef)}%"
        ),
    }

    # ETH long cleanliness gate monitor
    eth_gate_summary = summarize_eth_long_gate_impact_review(gate_records_df, eth_long_gate_audit_df)
    eth_effectiveness = "unclear"
    eth_freshness = "unstable_recently"
    eth_subset = "only_effective_on_eth_long"
    eth_note = str(eth_gate_summary.get("simple_takeaway") or "ETH long cleanliness gate still needs more data.")
    blocked_hyp_net = float(eth_gate_summary.get("blocked_eth_long_hypothetical_net_pnl", 0.0) or 0.0)
    blocked_hyp_pf = eth_gate_summary.get("blocked_eth_long_hypothetical_profit_factor")
    blocked_hyp_ef = eth_gate_summary.get("blocked_eth_long_hypothetical_early_failure_rate")
    blocked_count = int(eth_gate_summary.get("blocked_eth_long_count_by_new_gate", 0) or 0)
    if blocked_count <= 0:
        eth_effectiveness = "unclear"
        eth_subset = "weak_on_eth_long"
    elif (
        int(eth_gate_summary.get("blocked_eth_long_hypothetical_count", 0) or 0) >= 5
        and blocked_hyp_net < 0
        and blocked_hyp_pf is not None
        and float(blocked_hyp_pf) < 0.8
        and blocked_hyp_ef is not None
        and float(blocked_hyp_ef) >= 55.0
    ):
        eth_effectiveness = "effective"
    elif blocked_hyp_net < 0:
        eth_effectiveness = "weakening"
    else:
        eth_effectiveness = "likely_noisy"
        eth_subset = "weak_on_eth_long"

    eth_audit_work = prepare_trade_analysis(eth_long_gate_audit_df if eth_long_gate_audit_df is not None else pd.DataFrame())
    if not eth_audit_work.empty and "audit_block_reason" in eth_audit_work.columns:
        eth_audit_work = eth_audit_work[
            eth_audit_work["audit_block_reason"].astype(str) == "eth_long_continuation_not_clean_enough"
        ].copy()
    eth_earlier, eth_recent = split_factor_monitor_windows(eth_audit_work)
    eth_earlier_net = float(pd.to_numeric(eth_earlier.get("net_pnl"), errors="coerce").sum()) if not eth_earlier.empty else None
    eth_recent_net = float(pd.to_numeric(eth_recent.get("net_pnl"), errors="coerce").sum()) if not eth_recent.empty else None
    eth_freshness = classify_recent_freshness(eth_earlier_net, eth_recent_net, positive_is_good=False)
    factors["eth_long_cleanliness_gate"] = {
        "label": "ETH Long Cleanliness Gate",
        "effectiveness": eth_effectiveness,
        "freshness": eth_freshness,
        "subset_validity": eth_subset,
        "recommendation": factor_monitor_recommendation(eth_effectiveness, eth_freshness, prefer_narrow_gate=True),
        "note": eth_note,
    }

    # ATR regime monitor
    atr_summary = summarize_atr_regime_review(work)
    atr_regimes = atr_summary.get("regimes", {})
    atr_low = atr_regimes.get("low", {})
    atr_normal = atr_regimes.get("normal", {})
    atr_high = atr_regimes.get("high", {})
    atr_effectiveness = "unclear"
    if (
        int(atr_low.get("count", 0) or 0) >= 5
        and int(atr_normal.get("count", 0) or 0) >= 5
        and atr_low.get("profit_factor") is not None
        and atr_normal.get("profit_factor") is not None
        and atr_low.get("early_failure_rate") is not None
        and atr_normal.get("early_failure_rate") is not None
        and float(atr_low["profit_factor"]) < float(atr_normal["profit_factor"])
        and float(atr_low["early_failure_rate"]) >= float(atr_normal["early_failure_rate"]) + 15.0
    ):
        atr_effectiveness = "effective"
    elif (
        atr_low.get("early_failure_rate") is not None
        and atr_normal.get("early_failure_rate") is not None
        and abs(float(atr_low["early_failure_rate"]) - float(atr_normal["early_failure_rate"])) < 10.0
    ):
        atr_effectiveness = "unclear"
    else:
        atr_effectiveness = "weakening"

    atr_earlier_summary = summarize_atr_regime_review(earlier_work)
    atr_recent_summary = summarize_atr_regime_review(recent_work)
    atr_earlier_delta = None
    atr_recent_delta = None
    if atr_earlier_summary:
        e_low = atr_earlier_summary.get("regimes", {}).get("low", {})
        e_normal = atr_earlier_summary.get("regimes", {}).get("normal", {})
        if e_low.get("early_failure_rate") is not None and e_normal.get("early_failure_rate") is not None:
            atr_earlier_delta = float(e_low["early_failure_rate"]) - float(e_normal["early_failure_rate"])
    if atr_recent_summary:
        r_low = atr_recent_summary.get("regimes", {}).get("low", {})
        r_normal = atr_recent_summary.get("regimes", {}).get("normal", {})
        if r_low.get("early_failure_rate") is not None and r_normal.get("early_failure_rate") is not None:
            atr_recent_delta = float(r_low["early_failure_rate"]) - float(r_normal["early_failure_rate"])
    atr_freshness = classify_recent_freshness(atr_earlier_delta, atr_recent_delta, positive_is_good=True)

    atr_subset = "globally_ok"
    active_side_low_regime_deltas: Dict[Tuple[str, str], float] = {}
    for symbol, side in active_sides:
        side_group = work[(work["symbol"].astype(str) == symbol) & (work["side"].astype(str) == side)].copy()
        low_group = side_group[side_group["atr_regime_label"].astype(str) == "low"].copy()
        non_low_group = side_group[side_group["atr_regime_label"].astype(str) != "low"].copy()
        low_stats = summarize_trade_subset_stats(low_group)
        non_low_stats = summarize_trade_subset_stats(non_low_group)
        if int(low_stats.get("count", 0) or 0) >= 2 and int(non_low_stats.get("count", 0) or 0) >= 2:
            if low_stats.get("avg_pnl") is not None and non_low_stats.get("avg_pnl") is not None:
                active_side_low_regime_deltas[(symbol, side)] = float(non_low_stats["avg_pnl"]) - float(low_stats["avg_pnl"])
    if len([delta for delta in active_side_low_regime_deltas.values() if delta > 0]) == 1 and len(active_side_low_regime_deltas) >= 1:
        atr_subset = "only_effective_on_active_book_subset"

    factors["atr_regime"] = {
        "label": "ATR Regime",
        "effectiveness": atr_effectiveness,
        "freshness": atr_freshness,
        "subset_validity": atr_subset,
        "recommendation": factor_monitor_recommendation(atr_effectiveness, atr_freshness, prefer_narrow_gate=True),
        "note": (
            f"low early_failure={fmt_num(atr_low.get('early_failure_rate'))}% vs normal={fmt_num(atr_normal.get('early_failure_rate'))}%"
        ),
    }

    # Active book stability monitor
    active_distribution = summarize_active_book_distribution_review(work)
    active_takeaway = summarize_active_book_stability_takeaway(active_distribution)
    total_top3 = active_distribution.get("total_active_book_top_3_trade_share")
    total_top5 = active_distribution.get("total_active_book_top_5_trade_share")
    active_effectiveness = "effective"
    if total_top3 is None:
        active_effectiveness = "unclear"
    elif float(total_top3) > 100.0:
        active_effectiveness = "likely_noisy"
    elif float(total_top3) > 70.0:
        active_effectiveness = "weakening"

    active_earlier, active_recent = split_factor_monitor_windows(work[work["symbol"].astype(str).isin([item[0] for item in active_sides])].copy())
    earlier_distribution = summarize_active_book_distribution_review(active_earlier)
    recent_distribution = summarize_active_book_distribution_review(active_recent)
    earlier_top3 = earlier_distribution.get("total_active_book_top_3_trade_share")
    recent_top3 = recent_distribution.get("total_active_book_top_3_trade_share")
    active_freshness = None
    if earlier_top3 is None or recent_top3 is None:
        active_freshness = "unstable_recently"
    elif float(recent_top3) <= float(earlier_top3) + 10.0:
        active_freshness = "stable_recently"
    elif float(recent_top3) >= float(earlier_top3) + 20.0:
        active_freshness = "weakening_recently"
    else:
        active_freshness = "unstable_recently"

    concentrated_side = active_takeaway.get("most_large_winner_dependent_side", "")
    active_subset = "globally_ok"
    if "BTC/USDT:USDT LONG" in concentrated_side:
        active_subset = "weak_on_btc_long"
    elif "ETH/USDT:USDT LONG" in concentrated_side:
        active_subset = "weak_on_eth_long"
    elif concentrated_side:
        active_subset = "only_effective_on_active_book_subset"

    factors["active_book_distribution"] = {
        "label": "Active Book Distribution",
        "effectiveness": active_effectiveness,
        "freshness": active_freshness,
        "subset_validity": active_subset,
        "recommendation": factor_monitor_recommendation(active_effectiveness, active_freshness, prefer_narrow_gate=True),
        "note": (
            f"top_3_share={fmt_num(total_top3)}%, top_5_share={fmt_num(total_top5)}%, "
            f"cleanest={active_takeaway.get('cleanest_active_side') or 'none'}"
        ),
    }

    severity_rank = {
        "effective": 0,
        "unclear": 1,
        "weakening": 2,
        "likely_noisy": 3,
    }
    issue_map = {
        "signal_score_bucket": "score_bucket_noise",
        "entry_quality_stack": "entry_quality_misalignment",
        "eth_long_cleanliness_gate": "eth_long_cleanliness_decay",
        "atr_regime": "atr_regime_unclear",
        "active_book_distribution": (
            "btc_long_concentration"
            if factors.get("active_book_distribution", {}).get("subset_validity") == "weak_on_btc_long"
            else "active_book_concentration"
        ),
    }
    top_issue_key = max(
        factors.keys(),
        key=lambda key: (
            severity_rank.get(factors[key]["effectiveness"], 1),
            1 if factors[key]["freshness"] == "weakening_recently" else 0,
        ),
    )
    overall_status = "stable"
    if any(item["effectiveness"] == "likely_noisy" for item in factors.values()):
        overall_status = "noisy_score_detected" if factors["signal_score_bucket"]["effectiveness"] == "likely_noisy" else "some_factors_weakening"
    elif any(item["effectiveness"] in {"weakening", "unclear"} or item["freshness"] == "weakening_recently" for item in factors.values()):
        overall_status = "some_factors_weakening"

    return {
        "factors": factors,
        "status": overall_status,
        "top_factor_issue": "none" if overall_status == "stable" else issue_map.get(top_issue_key, top_issue_key),
    }


def append_active_book_stability_takeaway_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Active Book Stability Takeaway")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  cleanest_active_side: {summary.get('cleanest_active_side')}")
    lines.append(f"  most_large_winner_dependent_side: {summary.get('most_large_winner_dependent_side')}")
    lines.append(f"  overall_balance_assessment: {summary.get('overall_balance_assessment')}")
    lines.append("")


def append_factor_effectiveness_freshness_monitor_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Factor Effectiveness & Freshness Monitor")
    if not summary or not summary.get("factors"):
        lines.append("  none")
        lines.append("")
        return

    for key in [
        "signal_score_bucket",
        "entry_quality_stack",
        "eth_long_cleanliness_gate",
        "atr_regime",
        "active_book_distribution",
    ]:
        item = summary.get("factors", {}).get(key)
        if not item:
            continue
        lines.append(f"[{item.get('label', key)}]")
        lines.append(f"- effectiveness: {item.get('effectiveness')}")
        lines.append(f"- freshness: {item.get('freshness')}")
        lines.append(f"- subset_validity: {item.get('subset_validity')}")
        lines.append(f"- recommendation: {item.get('recommendation')}")
        lines.append(f"- note: {item.get('note')}")
    lines.append("")


def system_stability_metric_snapshot(value: Any) -> Any:
    numeric = pd.to_numeric(pd.Series([value]), errors="coerce").iloc[0]
    if pd.isna(numeric):
        return None
    numeric = float(numeric)
    if math.isinf(numeric):
        return "inf" if numeric > 0 else "-inf"
    return round(numeric, 6)


def eth_long_early_failure_rate_from_trades(trades_df: pd.DataFrame) -> Optional[float]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or "symbol" not in work.columns or "side" not in work.columns:
        return None
    eth_long = work[
        (work["symbol"].astype(str) == "ETH/USDT:USDT")
        & (work["side"].astype(str) == "LONG")
    ].copy()
    if eth_long.empty or "is_early_failure" not in eth_long.columns:
        return None
    return float(eth_long["is_early_failure"].mean() * 100.0)


def summarize_factor_monitor_warning_flags(summary: Dict[str, Any]) -> Dict[str, Any]:
    factors = dict(summary.get("factors", {}) or {})
    replace_candidate_factors = sorted(
        key for key, item in factors.items()
        if str(item.get("recommendation") or "") == "replace_candidate"
    )
    likely_noisy_factors = sorted(
        key for key, item in factors.items()
        if str(item.get("effectiveness") or "") == "likely_noisy"
    )
    weakening_recently_factors = sorted(
        key for key, item in factors.items()
        if str(item.get("freshness") or "") == "weakening_recently"
    )
    return {
        "replace_candidate_factors": replace_candidate_factors,
        "likely_noisy_factors": likely_noisy_factors,
        "weakening_recently_factors": weakening_recently_factors,
    }


def evaluate_system_stability_monitor(
    current_stats: Dict[str, Any],
    trades_df: pd.DataFrame,
    factor_monitor_summary: Dict[str, Any],
    mode: str,
    state_store: Optional[Dict[str, Any]] = None,
    persist: bool = True,
) -> Dict[str, Any]:
    store = upgrade_state_store_structure(state_store if state_store is not None else load_state_store())
    previous = merge_nested_dict(
        default_system_stability_monitor_state(),
        dict(store.get("system_stability_monitor", {}) or {}),
    )

    current_net_pnl = pd.to_numeric(pd.Series([current_stats.get("net_pnl")]), errors="coerce").iloc[0]
    current_profit_factor = pd.to_numeric(pd.Series([current_stats.get("profit_factor")]), errors="coerce").iloc[0]
    current_eth_long_early_failure_rate = pd.to_numeric(
        pd.Series([eth_long_early_failure_rate_from_trades(trades_df)]),
        errors="coerce",
    ).iloc[0]
    previous_net_pnl = pd.to_numeric(pd.Series([previous.get("last_net_pnl")]), errors="coerce").iloc[0]
    previous_profit_factor = pd.to_numeric(pd.Series([previous.get("last_profit_factor")]), errors="coerce").iloc[0]
    previous_eth_long_early_failure_rate = pd.to_numeric(
        pd.Series([previous.get("last_eth_long_early_failure_rate")]),
        errors="coerce",
    ).iloc[0]
    factor_flags = summarize_factor_monitor_warning_flags(factor_monitor_summary)

    warning_reasons: List[str] = []
    if not pd.isna(previous_net_pnl) and not pd.isna(current_net_pnl) and float(current_net_pnl) < float(previous_net_pnl):
        warning_reasons.append(
            f"net_pnl_down:{fmt_num(previous_net_pnl)}->{fmt_num(current_net_pnl)}"
        )
    if not pd.isna(previous_profit_factor) and not pd.isna(current_profit_factor) and float(current_profit_factor) < float(previous_profit_factor):
        warning_reasons.append(
            f"profit_factor_down:{fmt_num(previous_profit_factor)}->{fmt_num(current_profit_factor)}"
        )
    if (
        not pd.isna(previous_eth_long_early_failure_rate)
        and not pd.isna(current_eth_long_early_failure_rate)
        and float(current_eth_long_early_failure_rate) > float(previous_eth_long_early_failure_rate)
    ):
        warning_reasons.append(
            "eth_long_early_failure_up:"
            f"{fmt_num(previous_eth_long_early_failure_rate)}%->{fmt_num(current_eth_long_early_failure_rate)}%"
        )
    if factor_flags["replace_candidate_factors"]:
        warning_reasons.append(
            "factor_replace_candidate:" + "|".join(factor_flags["replace_candidate_factors"])
        )

    system_warning_today = bool(warning_reasons)
    signature_payload = {
        "date": datetime.now(timezone.utc).strftime("%Y-%m-%d"),
        "warning": system_warning_today,
        "warning_reasons": list(warning_reasons),
        "current_net_pnl": system_stability_metric_snapshot(current_net_pnl),
        "current_profit_factor": system_stability_metric_snapshot(current_profit_factor),
        "current_eth_long_early_failure_rate": system_stability_metric_snapshot(current_eth_long_early_failure_rate),
        "replace_candidate_factors": list(factor_flags["replace_candidate_factors"]),
    }
    warning_signature = hashlib.sha1(
        json.dumps(signature_payload, ensure_ascii=False, sort_keys=True).encode("utf-8")
    ).hexdigest()

    previous_streak = int(previous.get("system_warning_streak_days", 0) or 0)
    if str(previous.get("last_warning_signature") or "") == warning_signature:
        streak = previous_streak
    else:
        streak = previous_streak + 1 if system_warning_today else 0

    summary = {
        "system_warning_today": system_warning_today,
        "system_warning_streak_days": int(streak),
        "warning_reasons": warning_reasons,
        "current_net_pnl": None if pd.isna(current_net_pnl) else float(current_net_pnl),
        "previous_net_pnl": None if pd.isna(previous_net_pnl) else float(previous_net_pnl),
        "current_profit_factor": None if pd.isna(current_profit_factor) else float(current_profit_factor),
        "previous_profit_factor": None if pd.isna(previous_profit_factor) else float(previous_profit_factor),
        "current_eth_long_early_failure_rate": (
            None if pd.isna(current_eth_long_early_failure_rate) else float(current_eth_long_early_failure_rate)
        ),
        "previous_eth_long_early_failure_rate": (
            None if pd.isna(previous_eth_long_early_failure_rate) else float(previous_eth_long_early_failure_rate)
        ),
        "factor_monitor_flags": factor_flags,
        "last_evaluated_at": utc_now_str(),
        "last_evaluated_mode": str(mode),
        "last_warning_signature": warning_signature,
    }

    store["system_stability_monitor"] = {
        "system_warning_today": bool(summary["system_warning_today"]),
        "system_warning_streak_days": int(summary["system_warning_streak_days"]),
        "warning_reasons": list(summary["warning_reasons"]),
        "last_evaluated_at": summary["last_evaluated_at"],
        "last_evaluated_mode": summary["last_evaluated_mode"],
        "last_net_pnl": summary["current_net_pnl"],
        "last_profit_factor": summary["current_profit_factor"],
        "last_eth_long_early_failure_rate": summary["current_eth_long_early_failure_rate"],
        "last_factor_monitor_flags": factor_flags,
        "last_warning_signature": warning_signature,
    }
    if persist:
        with open(STATE_FILE, "w", encoding="utf-8") as f:
            json.dump(store, f, ensure_ascii=False, indent=2)
    return summary


def append_system_stability_monitor_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("System Stability Monitor")
    if not summary:
        lines.append("  system_warning_today: NO")
        lines.append("  system_warning_streak_days: 0")
        lines.append("  warning_reasons: none")
        lines.append("")
        return

    lines.append(f"  system_warning_today: {yes_no(bool(summary.get('system_warning_today', False)))}")
    lines.append(f"  system_warning_streak_days: {int(summary.get('system_warning_streak_days', 0) or 0)}")
    lines.append(f"  warning_reasons: {' | '.join(summary.get('warning_reasons', [])) or 'none'}")
    lines.append("")


def subset_max_drawdown_pct(group: pd.DataFrame) -> Optional[float]:
    if group.empty or "net_pnl" not in group.columns:
        return None
    pnl = pd.to_numeric(group.get("net_pnl"), errors="coerce").dropna()
    if pnl.empty:
        return None
    equity = (START_BALANCE + pnl.cumsum()).astype(float)
    peaks = equity.cummax()
    if len(peaks) == 0 or float(peaks.max()) <= 0:
        return None
    drawdowns = ((peaks - equity) / peaks.replace(0, np.nan)) * 100.0
    if drawdowns.dropna().empty:
        return 0.0
    return float(drawdowns.max())


def split_reason_tokens(value: Any) -> List[str]:
    tokens: List[str] = []
    for token in str(value or "").split("|"):
        item = str(token).strip()
        if item:
            tokens.append(item)
    return tokens


def top_text_reasons(values: List[str], limit: int = 3) -> List[str]:
    counts: Dict[str, int] = {}
    for value in values:
        label = str(value or "").strip()
        if not label or label.lower() == "none":
            continue
        counts[label] = counts.get(label, 0) + 1
    ordered = sorted(counts.items(), key=lambda item: (-item[1], item[0]))
    return [item[0] for item in ordered[:limit]]


def profile_stats_with_drawdown(group: pd.DataFrame) -> Dict[str, Any]:
    stats = summarize_trade_subset_stats(group)
    stats["max_drawdown_pct"] = subset_max_drawdown_pct(group)
    return stats


def label_list_from_profile_candidates(candidates: List[Tuple[str, Dict[str, Any]]]) -> List[str]:
    accepted: List[str] = []
    for label, stats in candidates:
        count = int(stats.get("count", 0) or 0)
        pf = stats.get("profit_factor")
        net = float(stats.get("net_pnl", 0.0) or 0.0)
        if count >= 3 and net > 0 and (pf is None or float(pf) >= 1.0):
            accepted.append(label)
    return accepted


def profile_status_label(sample_count: int) -> str:
    if sample_count >= 6:
        return "profiled"
    if sample_count > 0:
        return "sample_building"
    return "unprofiled"


def summarize_strategy_profile_layer(
    trades_df: pd.DataFrame,
    pred_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    pred_df = pred_df if pred_df is not None else pd.DataFrame()
    summary: Dict[str, Any] = {
        "symbols": {},
        "insight": "profile layer pending",
    }

    for spec in configured_symbol_specs():
        symbol = str(spec["symbol"])
        symbol_group = work[work["symbol"].astype(str) == symbol].copy() if not work.empty and "symbol" in work.columns else pd.DataFrame()
        coin_stats = profile_stats_with_drawdown(symbol_group)
        direction_profiles: Dict[str, Any] = {}
        regime_profiles: Dict[str, Any] = {}

        for side in ["LONG", "SHORT"]:
            direction_group = symbol_group[symbol_group["side"].astype(str) == side].copy() if not symbol_group.empty and "side" in symbol_group.columns else pd.DataFrame()
            direction_profiles[side] = profile_stats_with_drawdown(direction_group)

        for regime in ["trend", "mixed", "range"]:
            regime_group = (
                symbol_group[symbol_group["market_state_at_entry"].astype(str) == regime].copy()
                if not symbol_group.empty and "market_state_at_entry" in symbol_group.columns
                else pd.DataFrame()
            )
            regime_profiles[regime] = profile_stats_with_drawdown(regime_group)

        losing_group = symbol_group[pd.to_numeric(symbol_group.get("net_pnl"), errors="coerce") <= 0].copy() if not symbol_group.empty else pd.DataFrame()
        failure_patterns = top_text_reasons(
            list(losing_group.get("exit_reason", pd.Series(dtype=str)).fillna("").astype(str)),
            limit=3,
        )
        reject_values: List[str] = []
        if not pred_df.empty and "symbol" in pred_df.columns:
            pred_group = pred_df[pred_df["symbol"].astype(str) == symbol].copy()
            if "reject_reasons" in pred_group.columns:
                for value in pred_group["reject_reasons"].astype(str):
                    reject_values.extend(split_reason_tokens(value))

        preferred_directions = label_list_from_profile_candidates(list(direction_profiles.items()))
        preferred_regimes = label_list_from_profile_candidates(list(regime_profiles.items()))
        sample_count = int(coin_stats.get("count", 0) or 0)

        summary["symbols"][symbol] = {
            "status": profile_status_label(sample_count),
            "summary": (
                f"samples={sample_count}, preferred_directions={','.join(preferred_directions) or 'none'}, "
                f"preferred_regimes={','.join(preferred_regimes) or 'none'}"
            ),
            "sample_count": sample_count,
            "win_rate": coin_stats.get("win_rate"),
            "net_pnl": coin_stats.get("net_pnl"),
            "profit_factor": coin_stats.get("profit_factor"),
            "early_failure_rate": coin_stats.get("early_failure_rate"),
            "max_drawdown_pct": coin_stats.get("max_drawdown_pct"),
            "common_failure_patterns": failure_patterns,
            "preferred_directions": preferred_directions,
            "preferred_regimes": preferred_regimes,
            "common_reject_reasons": top_text_reasons(reject_values, limit=4),
            "coin_profile": coin_stats,
            "direction_profiles": direction_profiles,
            "regime_profiles": regime_profiles,
        }

    profiled_symbols = [
        (symbol, item)
        for symbol, item in summary["symbols"].items()
        if int(item.get("sample_count", 0) or 0) > 0
    ]
    if profiled_symbols:
        best_symbol, best_item = max(
            profiled_symbols,
            key=lambda item: float(item[1].get("net_pnl", 0.0) or 0.0),
        )
        summary["insight"] = (
            f"strongest current coin profile: {best_symbol} net_pnl={fmt_num(best_item.get('net_pnl'))}, "
            f"pf={fmt_num(best_item.get('profit_factor'))}"
        )
    else:
        summary["insight"] = "no symbol profile samples yet"
    return summary


def worst_status(values: List[str], default: str = "healthy") -> str:
    filtered = [str(value) for value in values if str(value)]
    if not filtered:
        return default
    return max(filtered, key=lambda label: FACTOR_HEALTH_RANK.get(str(label), -1))


def layer_health_from_stats(stats: Dict[str, Any], note_prefix: str) -> Dict[str, Any]:
    count = int(stats.get("count", stats.get("sample_count", 0)) or 0)
    pf = stats.get("profit_factor")
    net_pnl = float(stats.get("net_pnl", 0.0) or 0.0)
    early_failure = stats.get("early_failure_rate")
    status = "healthy"
    note = f"{note_prefix}: healthy"

    if count <= 0:
        status = "weak"
        note = f"{note_prefix}: no sample yet"
    elif count >= 10 and pf is not None and float(pf) < 0.8 and net_pnl < 0 and early_failure is not None and float(early_failure) >= 60.0:
        status = "retired"
        note = f"{note_prefix}: repeated failure cluster"
    elif count >= 8 and pf is not None and float(pf) < 0.9 and net_pnl < 0:
        status = "paused"
        note = f"{note_prefix}: negative edge, keep paused"
    elif (pf is not None and float(pf) < 1.0) or (early_failure is not None and float(early_failure) >= 55.0):
        status = "degraded"
        note = f"{note_prefix}: edge weakening"
    elif count < 4 or (pf is not None and float(pf) < 1.1) or (early_failure is not None and float(early_failure) >= 40.0):
        status = "weak"
        note = f"{note_prefix}: sample or quality still light"

    layer = default_layer_health(status=status, note=note)
    layer.update(
        {
            "sample_count": count,
            "profit_factor": pf,
            "net_pnl": net_pnl,
            "early_failure_rate": early_failure,
        }
    )
    return layer


def map_factor_monitor_status_to_health(summary: Dict[str, Any]) -> str:
    status = str(summary.get("status") or "stable")
    if status == "stable":
        return "healthy"
    if status == "some_factors_weakening":
        return "weak"
    if status == "replace_candidate":
        return "degraded"
    return "weak"


def summarize_layered_factor_health(
    trades_df: pd.DataFrame,
    pred_df: Optional[pd.DataFrame] = None,
    gate_records_df: Optional[pd.DataFrame] = None,
    eth_long_gate_audit_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    profile_summary = summarize_strategy_profile_layer(trades_df, pred_df=pred_df)
    factor_monitor_summary = summarize_factor_effectiveness_freshness_monitor(
        trades_df,
        gate_records_df=gate_records_df,
        eth_long_gate_audit_df=eth_long_gate_audit_df,
    )
    global_status = map_factor_monitor_status_to_health(factor_monitor_summary)
    summary: Dict[str, Any] = {
        "global": default_layer_health(
            status=global_status,
            note=f"global monitor: {factor_monitor_summary.get('top_factor_issue') or 'none'}",
        ),
        "symbols": {},
        "top_issue": factor_monitor_summary.get("top_factor_issue") or "none",
        "status": global_status,
    }

    for spec in configured_symbol_specs():
        symbol = str(spec["symbol"])
        profile_item = profile_summary.get("symbols", {}).get(symbol, {})
        coin_layer = layer_health_from_stats(profile_item.get("coin_profile", {}), f"{symbol} coin")
        directions = {
            side: layer_health_from_stats(profile_item.get("direction_profiles", {}).get(side, {}), f"{symbol} {side}")
            for side in ["LONG", "SHORT"]
        }
        regimes = {
            regime: layer_health_from_stats(profile_item.get("regime_profiles", {}).get(regime, {}), f"{symbol} {regime}")
            for regime in ["trend", "mixed", "range"]
        }
        symbol_status = worst_status(
            [coin_layer["status"], global_status] +
            [item["status"] for item in directions.values()] +
            [item["status"] for item in regimes.values()]
        )
        summary["symbols"][symbol] = {
            "status": symbol_status,
            "summary": (
                f"coin={coin_layer['status']}, "
                f"LONG={directions['LONG']['status']}, SHORT={directions['SHORT']['status']}, "
                f"trend={regimes['trend']['status']}, mixed={regimes['mixed']['status']}"
            ),
            "global": default_layer_health(
                status=global_status,
                note=f"global monitor: {factor_monitor_summary.get('top_factor_issue') or 'none'}",
            ),
            "coin": coin_layer,
            "directions": directions,
            "regimes": regimes,
            "top_issue": factor_monitor_summary.get("top_factor_issue") or "none",
        }

    summary["status"] = worst_status(
        [global_status] + [item.get("status", "healthy") for item in summary["symbols"].values()]
    )
    return summary


def graduation_track_from_stats(
    stats: Dict[str, Any],
    observation_bars: int,
    default_stage: str = "observing",
) -> Dict[str, Any]:
    count = int(stats.get("count", stats.get("sample_count", 0)) or 0)
    win_rate = stats.get("win_rate")
    net_pnl = float(stats.get("net_pnl", 0.0) or 0.0)
    pf = stats.get("profit_factor")
    early_failure = stats.get("early_failure_rate")
    max_dd = stats.get("max_drawdown_pct")

    stage = default_stage
    qualified = False
    reason = "sample_building"

    if count <= 0:
        stage = "observing" if observation_bars > 0 else "discovered"
        reason = "needs_observation_window"
    elif count < 4:
        stage = "observing"
        reason = "not_enough_paper_samples"
    elif net_pnl <= 0 or (pf is not None and float(pf) < 1.0) or (early_failure is not None and float(early_failure) >= 55.0):
        stage = "paper"
        reason = "paper_edge_not_stable"
    elif count < 8:
        stage = "paper"
        qualified = True
        reason = "paper_samples_accumulating"
    elif count < 16 or (pf is not None and float(pf) < 1.08) or (early_failure is not None and float(early_failure) > 45.0):
        stage = "semi_auto"
        qualified = True
        reason = "semi_auto_ready_but_not_live_ready"
    elif (pf is None or float(pf) >= 1.12) and (early_failure is None or float(early_failure) <= 40.0):
        stage = "live_ready"
        qualified = True
        reason = "clean_samples_across_window"
    else:
        stage = "semi_auto"
        qualified = True
        reason = "semi_auto_ready"

    track = default_graduation_track(stage=stage)
    track.update(
        {
            "stage": stage,
            "qualified": qualified,
            "reason": reason,
            "sample_count": count,
            "observation_bars": int(observation_bars),
            "win_rate": win_rate,
            "net_pnl": net_pnl,
            "profit_factor": pf,
            "max_drawdown_pct": max_dd,
            "early_failure_rate": early_failure,
            "consecutive_loss_risk": (
                "high" if early_failure is not None and float(early_failure) >= 55.0 else "normal"
            ),
        }
    )
    return track


def summarize_graduation_status(
    trades_df: pd.DataFrame,
    pred_df: Optional[pd.DataFrame] = None,
    factor_health_summary: Optional[Dict[str, Any]] = None,
) -> Dict[str, Any]:
    pred_df = pred_df if pred_df is not None else pd.DataFrame()
    profile_summary = summarize_strategy_profile_layer(trades_df, pred_df=pred_df)
    factor_health_summary = factor_health_summary or summarize_layered_factor_health(trades_df, pred_df=pred_df)
    summary: Dict[str, Any] = {"symbols": {}, "insight": ""}

    for spec in configured_symbol_specs():
        symbol = str(spec["symbol"])
        policy = symbol_policy_for_spec(spec)
        profile_item = profile_summary.get("symbols", {}).get(symbol, {})
        pred_group = pred_df[pred_df["symbol"].astype(str) == symbol].copy() if not pred_df.empty and "symbol" in pred_df.columns else pd.DataFrame()
        observation_bars = int(len(pred_group))
        coin_track = graduation_track_from_stats(
            profile_item.get("coin_profile", {}),
            observation_bars=observation_bars,
            default_stage=default_lifecycle_stage_for_spec(spec),
        )
        direction_tracks = {
            side: graduation_track_from_stats(
                profile_item.get("direction_profiles", {}).get(side, {}),
                observation_bars=observation_bars,
                default_stage="observing",
            )
            for side in ["LONG", "SHORT"]
        }
        regime_tracks = {
            regime: graduation_track_from_stats(
                profile_item.get("regime_profiles", {}).get(regime, {}),
                observation_bars=observation_bars,
                default_stage="observing",
            )
            for regime in ["trend", "mixed", "range"]
        }

        factor_item = factor_health_summary.get("symbols", {}).get(symbol, {})
        factor_status = str(factor_item.get("status") or "healthy")
        if not bool(spec.get("enabled", True)) or not bool(policy.get("enable_trading", True)):
            coin_track["stage"] = "disabled"
            coin_track["reason"] = "manual_disable"
        elif factor_status == "retired":
            coin_track["stage"] = "retired"
            coin_track["reason"] = "factor_retired"

        effective_posture = effective_policy_posture_for_spec(spec, policy=policy)

        summary["symbols"][symbol] = {
            "coin": coin_track,
            "directions": direction_tracks,
            "regimes": regime_tracks,
            "effective_policy_posture": effective_posture,
            "policy_lock_reasons": conservative_policy_lock_reasons(spec, policy),
            "last_review_time": utc_now_str(),
        }

    live_ready_symbols = [
        symbol
        for symbol, item in summary["symbols"].items()
        if str(item.get("coin", {}).get("stage")) == "live_ready"
    ]
    if live_ready_symbols:
        summary["insight"] = f"coin-level live_ready now: {', '.join(live_ready_symbols)}"
    else:
        summary["insight"] = "most symbols are still moving through observing/paper/semi_auto gates"
    return summary


def direction_stage_rank(graduation_item: Dict[str, Any], direction: str) -> int:
    stage = str(graduation_item.get("directions", {}).get(direction, {}).get("stage") or "observing")
    return GRADUATION_STAGE_RANK.get(stage, 0)


def regime_stage_rank(graduation_item: Dict[str, Any], regime: str) -> int:
    stage = str(graduation_item.get("regimes", {}).get(regime, {}).get("stage") or "observing")
    return GRADUATION_STAGE_RANK.get(stage, 0)


def coin_stage_rank(graduation_item: Dict[str, Any]) -> int:
    stage = str(graduation_item.get("coin", {}).get("stage") or "observing")
    return GRADUATION_STAGE_RANK.get(stage, 0)


def more_severe_health_status(current: str, candidate: str) -> str:
    current_rank = FACTOR_HEALTH_RANK.get(str(current), 0)
    candidate_rank = FACTOR_HEALTH_RANK.get(str(candidate), 0)
    return str(candidate) if candidate_rank > current_rank else str(current)


def build_profile_match_snapshot(
    profile_item: Dict[str, Any],
    direction: str,
    market: str,
) -> Dict[str, Any]:
    preferred_directions = list(profile_item.get("preferred_directions", []) or [])
    preferred_regimes = list(profile_item.get("preferred_regimes", []) or [])
    sample_count = int(profile_item.get("sample_count", 0) or 0)

    if direction not in {"LONG", "SHORT"}:
        return {
            "status": "no_direction",
            "direction_fit": "no_direction",
            "regime_fit": "pending",
            "score": 0.0,
            "summary": "no valid direction yet",
        }

    direction_fit = "preferred"
    if preferred_directions and direction not in preferred_directions:
        direction_fit = "misfit"
    elif not preferred_directions and sample_count <= 0:
        direction_fit = "unprofiled"
    elif not preferred_directions:
        direction_fit = "unproven"

    regime_fit = "preferred"
    if preferred_regimes and market not in preferred_regimes:
        regime_fit = "misfit"
    elif not preferred_regimes and sample_count <= 0:
        regime_fit = "unprofiled"
    elif not preferred_regimes:
        regime_fit = "unproven"

    fit_score_map = {
        "preferred": 0.50,
        "unproven": 0.30,
        "unprofiled": 0.20,
        "misfit": 0.05,
        "pending": 0.15,
        "no_direction": 0.0,
    }
    score = fit_score_map.get(direction_fit, 0.0) + fit_score_map.get(regime_fit, 0.0)
    if direction_fit == "preferred" and regime_fit == "preferred":
        status = "aligned"
    elif "misfit" in {direction_fit, regime_fit}:
        status = "mismatched"
    elif "unprofiled" in {direction_fit, regime_fit}:
        status = "sample_building"
    else:
        status = "partially_aligned"

    return {
        "status": status,
        "direction_fit": direction_fit,
        "regime_fit": regime_fit,
        "score": round(float(score), 4),
        "summary": f"direction={direction_fit}, regime={regime_fit}",
    }


def build_symbol_risk_layer_status(
    state: Dict[str, Any],
    profile_item: Dict[str, Any],
    factor_item: Dict[str, Any],
    direction: str,
    market: str,
    now_ts: pd.Timestamp,
) -> Dict[str, Any]:
    status = default_symbol_risk_layer_status()
    risk_guard = risk_guard_status(state, now_ts)
    status["summary"] = "existing risk guard retained; additive layered overlay attached"

    if bool(risk_guard.get("risk_guard_active", False)):
        status["global"] = "paused"
        status["coin"] = "paused"
        status["summary"] = f"risk guard active: {risk_guard.get('risk_guard_reason') or 'paused'}"
    else:
        dd_pct = float(risk_guard.get("current_balance_drawdown_pct", 0.0) or 0.0)
        if dd_pct >= 8.0:
            status["coin"] = "degraded"
        elif dd_pct >= 4.0:
            status["coin"] = "weak"

    direction_profile = profile_item.get("direction_profiles", {}).get(direction, {})
    regime_profile = profile_item.get("regime_profiles", {}).get(market, {})
    direction_health = layer_health_from_stats(direction_profile, f"{direction} risk review")["status"]
    regime_health = layer_health_from_stats(regime_profile, f"{market} risk review")["status"]
    if direction in {"LONG", "SHORT"}:
        status["direction"][direction] = direction_health
    if market in {"trend", "mixed", "range"}:
        status["regime"][market] = regime_health

    factor_status = str(factor_item.get("status") or "healthy")
    if factor_status in {"degraded", "paused", "retired"}:
        status["coin"] = more_severe_health_status(status["coin"], factor_status)

    return status


def scan_input_snapshot(result: Dict[str, Any], news_context: Optional[Dict[str, Any]] = None) -> Dict[str, Any]:
    df = result["df"]
    row = result["row"]
    spec = result["symbol_spec"]
    realtime_observation = dict(result.get("realtime_observation", {}) or {})
    essential_cols = ["close", "ema20", "ema50", "ema200", "rsi", "adx", "atr", "sar", "state"]
    recent_window = df.tail(min(len(df), 96)).copy()
    completeness_score = 0.0
    if not recent_window.empty:
        total_points = len(recent_window) * len(essential_cols)
        missing_points = 0
        for col in essential_cols:
            if col not in recent_window.columns:
                missing_points += len(recent_window)
            else:
                missing_points += int(recent_window[col].isna().sum())
        completeness_score = 1.0 - (missing_points / total_points if total_points > 0 else 1.0)

    avg_quote_volume_24h = None
    last_quote_volume = None
    if {"close", "volume"}.issubset(df.columns):
        quote_volume = pd.to_numeric(df["close"], errors="coerce") * pd.to_numeric(df["volume"], errors="coerce")
        avg_quote_volume_24h = float(quote_volume.tail(24).mean()) if not quote_volume.tail(24).dropna().empty else None
        last_quote_volume = float(quote_volume.iloc[-1]) if len(quote_volume.dropna()) > 0 else None

    atr_pct = safe_numeric(row.get("atr_pct"))
    return {
        "symbol": str(spec.get("symbol")),
        "enabled": bool(spec.get("enabled", True)),
        "scan_rank": int(spec.get("scan_rank", 999) or 999),
        "coin_class": coin_class_for_spec(spec),
        "avg_quote_volume_24h": avg_quote_volume_24h,
        "last_quote_volume": last_quote_volume,
        "atr_pct": atr_pct,
        "volatility_available": not pd.isna(atr_pct),
        "data_completeness_score": round(float(completeness_score), 4),
        "realtime_activity_score": float(realtime_observation.get("realtime_activity_score", 0.0) or 0.0),
        "realtime_activity_label": str(realtime_observation.get("realtime_activity_label") or "unavailable"),
        "realtime_breakout_watch": bool(realtime_observation.get("realtime_breakout_watch", False)),
        "realtime_status": str(realtime_observation.get("realtime_status") or "unavailable"),
        "news_context_hint": str((news_context or {}).get("news_context_hint") or "none"),
    }


def normalize_overlay_reason(
    reason: Optional[Any],
    spec: Optional[Dict[str, Any]] = None,
    graduation_status: Optional[Dict[str, Any]] = None,
) -> Optional[str]:
    text = str(reason or "").strip()
    if not text or text.lower() == "none":
        return None

    target_spec = spec if spec is not None else active_symbol_spec()
    policy = symbol_policy_for_spec(target_spec)
    guardrails = (
        list(dict(graduation_status or {}).get("policy_lock_reasons", []) or [])
        or conservative_policy_lock_reasons(target_spec, policy)
    )
    policy_posture = effective_policy_posture_for_spec(
        target_spec,
        policy=policy,
        graduation_status=graduation_status,
    )

    if text == "not_in_candidate_pool":
        return "scan_not_passed_candidate_stage"
    if text == "scan_rejected":
        return "scan_failed_candidate_entry"
    if text == "scan_pass_liquidity_volume_volatility_ok":
        return "scan_passed_to_candidate_visibility"
    if text == "candidate_waiting_for_tradable_qualification":
        return "candidate_visible_pending_tradable_checks"
    if text == "candidate_passed_profile_graduation_factor_health_risk_checks":
        return "tradable_qualified_after_profile_graduation_factor_health_risk_checks"
    if text == "no_symbol_cleared_tradable_pool":
        return "no_symbol_cleared_tradable_qualification"
    if text == "scheduler_not_applied_yet":
        return "scheduler_overlay_pending"
    if text.startswith("gate:symbol_policy_") or text.startswith("symbol_policy_"):
        return f"policy_block:{guardrails[0] if guardrails else policy_posture}"
    return text


def normalize_overlay_reason_list(
    reasons: Optional[List[Any]],
    spec: Optional[Dict[str, Any]] = None,
    graduation_status: Optional[Dict[str, Any]] = None,
) -> List[str]:
    normalized: List[str] = []
    for reason in reasons or []:
        item = normalize_overlay_reason(reason, spec=spec, graduation_status=graduation_status)
        if item and item not in normalized:
            normalized.append(item)
    return normalized


def block_reason_metadata(
    reason: Optional[Any],
    symbol: Optional[str] = None,
) -> Dict[str, Any]:
    text = str(reason or "").strip()
    normalized = normalize_overlay_reason(text, spec=symbol_spec_for_symbol(str(symbol or "")))
    if not normalized:
        return {
            "reason": None,
            "family": "none",
            "lane": "none",
            "expected_guardrail": False,
        }

    family = "timing_quality_gate"
    lane = "timing"
    expected_guardrail = False

    if normalized.startswith("policy_block:"):
        family = "policy_guardrail"
        lane = "structural"
        expected_guardrail = True
    elif "not_graduated" in normalized or normalized in {"coin_not_graduated_to_paper"}:
        family = "graduation_guardrail"
        lane = "structural"
        expected_guardrail = True
    elif normalized in {
        "scan_not_passed_candidate_stage",
        "scan_failed_candidate_entry",
        "experimental_realtime_unavailable",
        "data_completeness_too_low",
        "liquidity_unavailable",
        "liquidity_too_thin_for_candidate_pool",
        "recent_volume_unavailable",
        "recent_volume_too_thin_for_experimental",
    }:
        family = "scan_gate"
        lane = "structural"
    elif (
        normalized.startswith("score_below_")
        or "warning_overload" in normalized
        or normalized in {
            "eth_long_continuation_not_clean_enough",
            "btc_long_follow_through_not_stable",
            "mixed_low_atr_high_score_requires_strong_entry",
            "low_atr_short_extreme_score_requires_strong_entry",
        }
    ):
        family = "design_sensitive_threshold"
        lane = "design_sensitive"
    elif (
        normalized.startswith("volatility_")
        or normalized.startswith("atr_")
        or "low_atr" in normalized
    ):
        family = "volatility_gate"
        lane = "timing"
    elif normalized in {"no_valid_direction", "market_state_not_compatible"}:
        family = "direction_or_regime_gate"
        lane = "timing"
    elif (
        normalized.startswith("gate:")
        or "sar_" in normalized
        or "follow_through" in normalized
        or "structure_not_clean" in normalized
        or "breakout_quality" in normalized
        or "continuation_quality" in normalized
        or "entry_quality_weak" in normalized
        or "adx_" in normalized
        or "trend_alignment" in normalized
        or "regime_not_compatible" in normalized
    ):
        family = "timing_quality_gate"
        lane = "timing"

    return {
        "reason": normalized,
        "family": family,
        "lane": lane,
        "expected_guardrail": expected_guardrail,
    }


def summarize_block_reason_counter(
    reason_counts: Dict[str, int],
    lane: Optional[str] = None,
) -> str:
    items: List[str] = []
    for reason, count in sorted(reason_counts.items(), key=lambda item: (-int(item[1]), item[0])):
        metadata = block_reason_metadata(reason)
        if lane is not None and metadata.get("lane") != lane:
            continue
        items.append(f"{metadata.get('reason')}={int(count)}")
    return ", ".join(items) if items else "none"


def format_symbol_reason_map(reason_map: Dict[str, Any]) -> str:
    if not reason_map:
        return "none"

    ordered_symbols = [str(spec["symbol"]) for spec in configured_symbol_specs()]
    remaining_symbols = sorted(set(str(symbol) for symbol in reason_map.keys()) - set(ordered_symbols))
    parts: List[str] = []
    for symbol in ordered_symbols + remaining_symbols:
        if symbol not in reason_map:
            continue
        reasons = reason_map.get(symbol, [])
        if isinstance(reasons, list):
            reason_text = "|".join(str(item) for item in reasons if str(item).strip()) or "none"
        else:
            reason_text = str(reasons or "none")
        parts.append(f"{symbol}={reason_text}")
    return "; ".join(parts) if parts else "none"


def evaluate_market_scan_snapshots(
    raw_snapshots: List[Dict[str, Any]],
) -> Dict[str, Dict[str, Any]]:
    if not raw_snapshots:
        return {}

    max_avg_quote_volume = max(
        (float(item.get("avg_quote_volume_24h") or 0.0) for item in raw_snapshots),
        default=0.0,
    )
    max_last_quote_volume = max(
        (float(item.get("last_quote_volume") or 0.0) for item in raw_snapshots),
        default=0.0,
    )
    evaluated: Dict[str, Dict[str, Any]] = {}
    entry_cfg = entry_filter_config()

    for raw in raw_snapshots:
        symbol = str(raw["symbol"])
        reject_reasons: List[str] = []
        notes: List[str] = []
        coin_class = str(raw.get("coin_class") or "candidate")
        avg_quote_volume = float(raw.get("avg_quote_volume_24h") or 0.0)
        last_quote_volume = float(raw.get("last_quote_volume") or 0.0)
        liquidity_ratio = (avg_quote_volume / max_avg_quote_volume) if max_avg_quote_volume > 0 else 0.0
        volume_ratio = (last_quote_volume / max_last_quote_volume) if max_last_quote_volume > 0 else 0.0
        completeness_score = float(raw.get("data_completeness_score", 0.0) or 0.0)
        atr_pct = raw.get("atr_pct")
        realtime_score = float(raw.get("realtime_activity_score", 0.0) or 0.0)
        realtime_status = str(raw.get("realtime_status") or "unavailable")

        if coin_class == "blacklist":
            reject_reasons.append("coin_class_blacklist")
        if not bool(raw.get("enabled", True)):
            reject_reasons.append("symbol_disabled")
        if completeness_score < 0.97:
            reject_reasons.append("data_completeness_too_low")
        if avg_quote_volume <= 0:
            reject_reasons.append("liquidity_unavailable")
        elif liquidity_ratio < 0.03 and coin_class not in {"core"}:
            reject_reasons.append("liquidity_too_thin_for_candidate_pool")
        if last_quote_volume <= 0:
            reject_reasons.append("recent_volume_unavailable")
        elif volume_ratio < 0.02 and coin_class == "experimental":
            reject_reasons.append("recent_volume_too_thin_for_experimental")
        if pd.isna(atr_pct):
            reject_reasons.append("volatility_unavailable")
        else:
            if float(atr_pct) < float(entry_cfg["vol_min_atr_pct"]):
                reject_reasons.append("scan_volatility_too_low")
            if float(atr_pct) > float(entry_cfg["vol_max_atr_pct"]):
                reject_reasons.append("scan_volatility_too_high")
        if realtime_status == "unavailable" and coin_class == "experimental":
            reject_reasons.append("experimental_realtime_unavailable")
        elif realtime_score < 0.05:
            notes.append("realtime_activity_soft_watch")
        if bool(raw.get("realtime_breakout_watch", False)):
            notes.append("realtime_breakout_watch")

        candidate_flag = len(reject_reasons) == 0
        score = (
            (liquidity_ratio * 40.0) +
            (volume_ratio * 25.0) +
            (max(min(completeness_score, 1.0), 0.0) * 20.0) +
            (min(max(realtime_score, 0.0), 1.0) * 10.0) +
            (5.0 if bool(raw.get("realtime_breakout_watch", False)) else 0.0)
        )
        evaluated[symbol] = merge_nested_dict(
            raw,
            {
                "liquidity_ratio": round(float(liquidity_ratio), 4),
                "volume_ratio": round(float(volume_ratio), 4),
                "scan_score": round(float(score), 2),
                "candidate_flag": candidate_flag,
                "scan_pass_reasons": notes if candidate_flag else [],
                "scan_reject_reasons": normalize_overlay_reason_list(reject_reasons, spec=symbol_spec_for_symbol(symbol)),
                "current_pool": CANDIDATE_POOL if candidate_flag else MARKET_SCAN_POOL,
                "pool_enter_reason": (
                    "scan_passed_to_candidate_visibility"
                    if candidate_flag
                    else "scan_failed_candidate_entry"
                ),
                "last_pool_reject_reason": (
                    normalize_overlay_reason(reject_reasons[0], spec=symbol_spec_for_symbol(symbol))
                    if reject_reasons else None
                ),
            },
        )
    return evaluated


def non_slot_gate_reasons(gate: Dict[str, Any]) -> List[str]:
    reasons = [str(reason) for reason in gate.get("reject_reasons", gate.get("reasons", [])) or []]
    return [reason for reason in reasons if reason != "position_already_open"]


def evaluate_tradable_snapshot(
    result: Dict[str, Any],
    scan_snapshot: Dict[str, Any],
    profile_item: Dict[str, Any],
    factor_item: Dict[str, Any],
    graduation_item: Dict[str, Any],
) -> Dict[str, Any]:
    signal = result["signal"]
    gate = result["gate"]
    state = result["state"]
    row = result["row"]
    symbol_spec = result["symbol_spec"]
    direction = str(signal.get("direction") or "NONE")
    market = str(row.get("state") or "mixed")
    scan_passed = bool(scan_snapshot.get("candidate_flag", False))
    profile_match = build_profile_match_snapshot(profile_item, direction, market)
    risk_layer = build_symbol_risk_layer_status(
        state,
        profile_item,
        factor_item,
        direction=direction,
        market=market,
        now_ts=pd.Timestamp(row["time"]),
    )
    reject_reasons: List[str] = []
    warnings: List[str] = []

    if not scan_passed:
        reject_reasons.append("not_in_candidate_pool")
    if direction not in {"LONG", "SHORT"}:
        reject_reasons.append("no_valid_direction")
    if not bool(strategy_profile_for_state(market).get("allow_trades", False)):
        reject_reasons.append("market_state_not_compatible")

    gate_reasons = non_slot_gate_reasons(gate)
    if gate_reasons:
        reject_reasons.append(f"gate:{gate_reasons[0]}")

    if coin_stage_rank(graduation_item) < GRADUATION_STAGE_RANK["paper"]:
        reject_reasons.append("coin_not_graduated_to_paper")
    if direction in {"LONG", "SHORT"} and direction_stage_rank(graduation_item, direction) < GRADUATION_STAGE_RANK["paper"]:
        reject_reasons.append(f"{direction.lower()}_not_graduated_to_paper")
    if regime_stage_rank(graduation_item, market) < GRADUATION_STAGE_RANK["paper"]:
        reject_reasons.append(f"{market}_regime_not_graduated_to_paper")

    factor_direction_status = str(factor_item.get("directions", {}).get(direction, {}).get("status") or "healthy")
    factor_regime_status = str(factor_item.get("regimes", {}).get(market, {}).get("status") or "healthy")
    if str(factor_item.get("status") or "healthy") in {"paused", "retired"}:
        reject_reasons.append("coin_factor_health_not_tradable")
    if factor_direction_status in {"paused", "retired"}:
        reject_reasons.append(f"{direction.lower()}_factor_health_not_tradable")
    if factor_regime_status in {"paused", "retired"}:
        reject_reasons.append(f"{market}_factor_health_not_tradable")

    if str(risk_layer.get("global") or "healthy") == "paused" or str(risk_layer.get("coin") or "healthy") == "paused":
        reject_reasons.append("risk_guard_paused")

    if profile_match["status"] in {"mismatched"}:
        warnings.append("profile_fit_mismatched")
    elif profile_match["status"] in {"sample_building"}:
        warnings.append("profile_fit_sample_building")

    if str(factor_item.get("status") or "healthy") == "weak":
        warnings.append("coin_factor_health_weak")
    if factor_direction_status == "weak":
        warnings.append(f"{direction.lower()}_factor_health_weak")
    if factor_regime_status == "weak":
        warnings.append(f"{market}_factor_health_weak")
    if str(risk_layer.get("coin") or "healthy") in {"weak", "degraded"}:
        warnings.append(f"coin_risk_{risk_layer.get('coin')}")
    if direction in {"LONG", "SHORT"} and str(risk_layer.get("direction", {}).get(direction) or "healthy") in {"weak", "degraded"}:
        warnings.append(f"{direction.lower()}_risk_{risk_layer.get('direction', {}).get(direction)}")

    normalized_reject_reasons = normalize_overlay_reason_list(
        reject_reasons,
        spec=symbol_spec,
        graduation_status=graduation_item,
    )
    tradable_flag = scan_passed and len(normalized_reject_reasons) == 0
    return {
        "tradable_flag": tradable_flag,
        "current_pool": (
            TRADABLE_POOL
            if tradable_flag
            else CANDIDATE_POOL
            if scan_passed
            else MARKET_SCAN_POOL
        ),
        "pool_enter_reason": (
            "tradable_qualified_after_profile_graduation_factor_health_risk_checks"
            if tradable_flag
            else "candidate_visible_pending_tradable_checks"
            if scan_passed
            else "scan_failed_candidate_entry"
        ),
        "last_pool_reject_reason": normalized_reject_reasons[0] if normalized_reject_reasons else None,
        "profile_match": profile_match,
        "risk_layer": risk_layer,
        "reject_reasons": normalized_reject_reasons,
        "warnings": normalize_reason_list(warnings),
    }


def scheduler_health_score(status: str) -> float:
    return {
        "healthy": 1.0,
        "weak": 0.65,
        "degraded": 0.30,
        "paused": 0.0,
        "retired": -0.5,
    }.get(str(status), 0.5)


def build_scheduler_plan(
    symbol_contexts: Dict[str, Dict[str, Any]],
) -> Dict[str, Any]:
    ranked_items: List[Dict[str, Any]] = []
    actual_open_positions = [
        context
        for context in symbol_contexts.values()
        if bool(context.get("result", {}).get("state", {}).get("open_position"))
    ]

    for context in symbol_contexts.values():
        result = context["result"]
        symbol_spec = result["symbol_spec"]
        signal = result["signal"]
        row = result["row"]
        direction = str(signal.get("direction") or "NONE")
        market = str(row.get("state") or "mixed")
        tradable_snapshot = context["tradable_snapshot"]
        profile_match = tradable_snapshot["profile_match"]
        factor_item = context["factor_item"]
        graduation_item = context["graduation_item"]
        scan_snapshot = context["scan_snapshot"]
        realtime_observation = dict(result.get("realtime_observation", {}) or {})
        news_context = dict(context.get("news_context", {}) or {})

        quality_rank = {
            "strong": 1.0,
            "acceptable": 0.72,
            "weak": 0.20,
            "unknown": 0.10,
        }.get(str(signal.get("selected_entry_quality_label") or "unknown"), 0.10)
        factor_score = scheduler_health_score(str(factor_item.get("status") or "healthy"))
        lifecycle_score = max(coin_stage_rank(graduation_item), 0) * 0.12
        direction_stage_score = max(direction_stage_rank(graduation_item, direction), 0) * 0.10 if direction in {"LONG", "SHORT"} else 0.0
        regime_stage_score = max(regime_stage_rank(graduation_item, market), 0) * 0.08
        realtime_score = min(max(float(realtime_observation.get("realtime_activity_score", 0.0) or 0.0), 0.0), 1.0)
        breakout_bonus = 0.08 if bool(realtime_observation.get("realtime_breakout_watch", False)) else 0.0
        news_penalty = (
            0.08 if str(news_context.get("news_risk_flag") or "none") == "caution"
            else 0.02 if str(news_context.get("news_risk_flag") or "none") == "elevated"
            else 0.0
        )
        scan_score = min(max(float(scan_snapshot.get("scan_score", 0.0) or 0.0) / 100.0, 0.0), 1.0)
        signal_score = min(max(int(signal.get("score", 0) or 0) / 100.0, 0.0), 1.0)
        profile_score = min(max(float(profile_match.get("score", 0.0) or 0.0), 0.0), 1.0)
        tradable_bonus = 0.60 if bool(tradable_snapshot.get("tradable_flag", False)) else 0.0

        scheduler_score = (
            tradable_bonus +
            (signal_score * 0.35) +
            (quality_rank * 0.18) +
            (profile_score * 0.16) +
            (factor_score * 0.12) +
            lifecycle_score +
            direction_stage_score +
            regime_stage_score +
            (realtime_score * 0.10) +
            (scan_score * 0.05) +
            breakout_bonus -
            news_penalty
        )

        primary_risks = list(tradable_snapshot.get("warnings", []) or [])
        if str(news_context.get("news_risk_flag") or "none") == "caution":
            primary_risks.append("news_caution_auxiliary_penalty")
        if bool(result["state"].get("open_position")):
            primary_risks.append("existing_open_position_shadow")
        ranked_items.append(
            {
                "symbol": context["symbol"],
                "symbol_spec": symbol_spec,
                "direction": direction,
                "market_state": market,
                "scheduler_score": round(float(scheduler_score), 4),
                "tradable_flag": bool(tradable_snapshot.get("tradable_flag", False)),
                "current_pool": str(tradable_snapshot.get("current_pool") or MARKET_SCAN_POOL),
                "lifecycle_stage": str(graduation_item.get("coin", {}).get("stage") or "observing"),
                "profile_match_status": profile_match.get("status"),
                "factor_health_status": factor_item.get("status"),
                "scan_score": scan_snapshot.get("scan_score"),
                "primary_risks": normalize_reason_list(primary_risks),
                "context": context,
            }
        )

    ranked_items.sort(
        key=lambda item: (
            1 if item["tradable_flag"] else 0,
            float(item["scheduler_score"]),
            int(item["context"]["result"]["signal"].get("score", 0) or 0),
            -int(item["context"]["scan_snapshot"].get("scan_rank", 999) or 999),
        ),
        reverse=True,
    )

    for index, item in enumerate(ranked_items, start=1):
        item["rank"] = index

    selected_item: Optional[Dict[str, Any]] = None
    decision = "no_trade"
    decision_reason = "no_symbol_cleared_tradable_qualification"
    allow_active_position_pool = False

    if actual_open_positions:
        actual_open_positions_sorted = sorted(
            actual_open_positions,
            key=lambda ctx: (
                int(ctx["scan_snapshot"].get("scan_rank", 999) or 999),
                -float(ctx["scan_snapshot"].get("scan_score", 0.0) or 0.0),
            ),
        )
        selected_item = next(
            (item for item in ranked_items if item["symbol"] == actual_open_positions_sorted[0]["symbol"]),
            ranked_items[0] if ranked_items else None,
        )
        decision = "hold_existing_active_position"
        decision_reason = "legacy_open_position_retained_until_execution_layer_is_upgraded"
        allow_active_position_pool = True
    else:
        selected_item = next((item for item in ranked_items if item["tradable_flag"]), None)
        if selected_item is not None:
            context = selected_item["context"]
            graduation_item = context["graduation_item"]
            market = selected_item["market_state"]
            direction = selected_item["direction"]
            allow_active_position_pool = (
                coin_stage_rank(graduation_item) >= GRADUATION_STAGE_RANK["semi_auto"]
                and direction_stage_rank(graduation_item, direction) >= GRADUATION_STAGE_RANK["semi_auto"]
                and regime_stage_rank(graduation_item, market) >= GRADUATION_STAGE_RANK["paper"]
            )
            decision = "execute_candidate" if allow_active_position_pool else "no_trade"
            decision_reason = (
                "highest_ranked_tradable_symbol_is_eligible_for_semi_auto_validation"
                if allow_active_position_pool
                else "selected_symbol_not_yet_graduated_for_active_position_pool"
            )

    candidate_rankings: List[Dict[str, Any]] = []
    for item in ranked_items:
        not_selected_reason = "selected"
        if selected_item is None:
            not_selected_reason = item["context"]["tradable_snapshot"].get("last_pool_reject_reason") or "no_trade"
        elif item["symbol"] != selected_item["symbol"]:
            if not bool(item["tradable_flag"]):
                not_selected_reason = item["context"]["tradable_snapshot"].get("last_pool_reject_reason") or "not_tradable"
            else:
                not_selected_reason = f"ranked_behind_{selected_item['symbol']}"
        candidate_rankings.append(
            {
                "symbol": item["symbol"],
                "rank": int(item["rank"]),
                "scheduler_score": float(item["scheduler_score"]),
                "direction": item["direction"],
                "market_state": item["market_state"],
                "tradable_flag": bool(item["tradable_flag"]),
                "current_pool": item["current_pool"],
                "lifecycle_stage": item["lifecycle_stage"],
                "profile_match_status": item["profile_match_status"],
                "factor_health_status": item["factor_health_status"],
                "scan_score": item["scan_score"],
                "primary_risks": list(item["primary_risks"]),
                "not_selected_reason": normalize_overlay_reason(
                    not_selected_reason,
                    spec=item.get("symbol_spec"),
                    graduation_status=item["context"].get("graduation_item", {}),
                ) or "none",
                "allow_active_position_pool": bool(
                    allow_active_position_pool and selected_item is not None and item["symbol"] == selected_item["symbol"]
                ),
            }
        )

    return {
        "generated_at": utc_now_str(),
        "decision": decision,
        "decision_reason": decision_reason,
        "selected_symbol": selected_item["symbol"] if selected_item is not None else None,
        "selected_direction": selected_item["direction"] if selected_item is not None else "NONE",
        "selected_market_state": selected_item["market_state"] if selected_item is not None else "none",
        "selected_rank": selected_item["rank"] if selected_item is not None else None,
        "selected_scheduler_score": selected_item["scheduler_score"] if selected_item is not None else None,
        "allow_active_position_pool": bool(allow_active_position_pool),
        "candidate_rankings": candidate_rankings,
        "active_position_conflict_count": int(len(actual_open_positions)),
    }


def build_pool_member_entry(symbol: str, context: Dict[str, Any]) -> Dict[str, Any]:
    graduation_item = context["graduation_item"]
    factor_item = context["factor_item"]
    return {
        "symbol": symbol,
        "scan_rank": int(context["scan_snapshot"].get("scan_rank", 999) or 999),
        "current_pool": context["final_pool"],
        "pool_enter_reason": context["pool_enter_reason"],
        "last_pool_reject_reason": context["last_pool_reject_reason"],
        "coin_class": context["scan_snapshot"].get("coin_class"),
        "lifecycle_stage": graduation_item.get("coin", {}).get("stage"),
        "factor_health_status": factor_item.get("status"),
        "profile_status": context["profile_item"].get("status"),
        "graduation_status": graduation_item.get("coin", {}).get("stage"),
        "direction": context["result"]["signal"].get("direction"),
        "market_state": context["result"]["row"].get("state"),
    }


def enrich_trade_plan_preview_with_scheduler(
    preview: Dict[str, Any],
    context: Dict[str, Any],
    scheduler_plan: Dict[str, Any],
) -> Dict[str, Any]:
    preview = dict(preview or {})
    symbol = str(context["symbol"])
    ranking_lookup = {
        str(item.get("symbol")): item
        for item in scheduler_plan.get("candidate_rankings", [])
    }
    ranking_item = ranking_lookup.get(symbol, {})
    graduation_item = context["graduation_item"]
    preview.update(
        {
            "planned_current_pool": context["final_pool"],
            "planned_pool_enter_reason": normalize_overlay_reason(
                context["pool_enter_reason"],
                spec=context["result"]["symbol_spec"],
                graduation_status=graduation_item,
            ),
            "planned_lifecycle_stage": graduation_item.get("coin", {}).get("stage"),
            "planned_profile_status": context["profile_item"].get("status"),
            "planned_factor_health_status": context["factor_item"].get("status"),
            "planned_graduation_stage": graduation_item.get("coin", {}).get("stage"),
            "planned_scheduler_rank": ranking_item.get("rank"),
            "planned_scheduler_score": ranking_item.get("scheduler_score"),
            "planned_scheduler_selected": bool(scheduler_plan.get("selected_symbol") == symbol),
            "planned_allow_active_position_pool": bool(ranking_item.get("allow_active_position_pool", False)),
            "planned_policy_context": symbol_policy_summary_text(
                context["result"]["symbol_spec"],
                graduation_status=graduation_item,
            ),
            "planned_execution_posture": execution_posture_label(
                context["result"]["symbol_spec"],
                graduation_status=graduation_item,
                margin_mode=preview.get("planned_margin_mode"),
            ),
            "planned_competition_note": (
                ranking_item.get("not_selected_reason")
                or normalize_overlay_reason(
                    scheduler_plan.get("decision_reason"),
                    spec=context["result"]["symbol_spec"],
                    graduation_status=graduation_item,
                )
                or "none"
            ),
            "planned_primary_risks": list(ranking_item.get("primary_risks", [])),
        }
    )
    base_summary = str(preview.get("planned_trade_plan_summary") or "no_summary")
    preview["planned_trade_plan_summary"] = (
        f"{base_summary} | pool={preview.get('planned_current_pool')} "
        f"| rank={preview.get('planned_scheduler_rank')} "
        f"| selected={yes_no(bool(preview.get('planned_scheduler_selected', False)))}"
    )
    return preview


def update_prediction_log_with_pool_overlay(
    scan_results: List[Dict[str, Any]],
    symbol_contexts: Dict[str, Dict[str, Any]],
    scheduler_plan: Dict[str, Any],
) -> None:
    pred_df = read_csv_safe(PREDICTION_LOG)
    if pred_df.empty or "symbol" not in pred_df.columns or "time" not in pred_df.columns:
        return

    if "signal_score" in pred_df.columns:
        pred_df["signal_score_bucket"] = pd.to_numeric(
            pred_df.get("signal_score"),
            errors="coerce",
        ).apply(lambda value: signal_score_bucket_label(value, extended=True))
    if {"signal_score_bucket", "entry_quality_label"}.issubset(pred_df.columns):
        pred_df["quality_noise_flag"] = (
            pred_df["signal_score_bucket"].fillna("unknown").astype(str).eq("90+")
            & pred_df["entry_quality_label"].fillna("unknown").astype(str).ne("strong")
        )
    if {"market_state", "direction", "atr_pct"}.issubset(pred_df.columns):
        atr_regime_series = pd.to_numeric(pred_df["atr_pct"], errors="coerce").apply(classify_atr_regime_label)
        pred_df["fragile_volatility_context"] = np.where(
            pred_df["market_state"].fillna("").astype(str).eq("mixed") & atr_regime_series.eq("low"),
            "mixed_low_atr",
            np.where(
                pred_df["direction"].fillna("").astype(str).eq("SHORT") & atr_regime_series.eq("low"),
                "short_low_atr",
                "none",
            ),
        )

    for result in scan_results:
        symbol = str(result["symbol"])
        context = symbol_contexts.get(symbol)
        if context is None:
            continue
        row_time = to_iso(pd.Timestamp(result["row"]["time"]))
        mask = (
            pred_df["symbol"].astype(str) == symbol
        ) & (
            pred_df["time"].astype(str) == row_time
        )
        if not bool(mask.any()):
            continue

        graduation_item = context["graduation_item"]
        factor_item = context["factor_item"]
        ranking_item = next(
            (item for item in scheduler_plan.get("candidate_rankings", []) if str(item.get("symbol")) == symbol),
            {},
        )
        overlay = {
            "current_pool": context["final_pool"],
            "pool_enter_reason": context["pool_enter_reason"],
            "last_pool_reject_reason": context["last_pool_reject_reason"],
            "coin_class": context["scan_snapshot"].get("coin_class"),
            "lifecycle_stage": graduation_item.get("coin", {}).get("stage"),
            "profile_status": context["profile_item"].get("status"),
            "factor_health_status": factor_item.get("status"),
            "graduation_coin_stage": graduation_item.get("coin", {}).get("stage"),
            "graduation_long_stage": graduation_item.get("directions", {}).get("LONG", {}).get("stage"),
            "graduation_short_stage": graduation_item.get("directions", {}).get("SHORT", {}).get("stage"),
            "graduation_trend_stage": graduation_item.get("regimes", {}).get("trend", {}).get("stage"),
            "graduation_mixed_stage": graduation_item.get("regimes", {}).get("mixed", {}).get("stage"),
            "graduation_range_stage": graduation_item.get("regimes", {}).get("range", {}).get("stage"),
            "scheduler_rank": ranking_item.get("rank"),
            "scheduler_score": ranking_item.get("scheduler_score"),
            "scheduler_selected": bool(scheduler_plan.get("selected_symbol") == symbol),
            "scheduler_allow_active_position_pool": bool(ranking_item.get("allow_active_position_pool", False)),
            "scheduler_not_selected_reason": ranking_item.get("not_selected_reason"),
            "scheduler_primary_risks": "|".join(ranking_item.get("primary_risks", [])),
        }
        for key, value in overlay.items():
            if key not in pred_df.columns:
                pred_df[key] = pd.Series([None] * len(pred_df), dtype="object")
            else:
                pred_df[key] = pred_df[key].astype("object")
            pred_df.loc[mask, key] = value

    pred_df.to_csv(PREDICTION_LOG, index=False)


def build_pool_summary_payload(
    symbol_contexts: Dict[str, Dict[str, Any]],
    pool_state: Dict[str, Any],
    transition_log: List[Dict[str, Any]],
) -> Dict[str, Any]:
    scan_visible_symbols = [item["symbol"] for item in pool_state.get(MARKET_SCAN_POOL, [])]
    scan_passed_symbols = [
        symbol
        for symbol, context in symbol_contexts.items()
        if bool(context.get("scan_snapshot", {}).get("candidate_flag", False))
    ]
    candidate_visible_symbols = [
        symbol
        for symbol, context in symbol_contexts.items()
        if str(context.get("final_pool") or MARKET_SCAN_POOL) in {CANDIDATE_POOL, TRADABLE_POOL, ACTIVE_POSITION_POOL}
    ]
    candidate_waiting_symbols = [
        symbol
        for symbol, context in symbol_contexts.items()
        if str(context.get("final_pool") or MARKET_SCAN_POOL) == CANDIDATE_POOL
    ]
    tradable_symbols = [item["symbol"] for item in pool_state.get(TRADABLE_POOL, [])]
    active_position_symbols = [item["symbol"] for item in pool_state.get(ACTIVE_POSITION_POOL, [])]
    return {
        "market_scan_pool_count": len(pool_state.get(MARKET_SCAN_POOL, [])),
        "candidate_pool_count": len(pool_state.get(CANDIDATE_POOL, [])),
        "tradable_pool_count": len(pool_state.get(TRADABLE_POOL, [])),
        "active_position_pool_count": len(pool_state.get(ACTIVE_POSITION_POOL, [])),
        "market_scan_symbols": scan_visible_symbols,
        "candidate_symbols": candidate_visible_symbols,
        "tradable_symbols": tradable_symbols,
        "active_position_symbols": active_position_symbols,
        "scan_visible_count": len(scan_visible_symbols),
        "scan_visible_symbols": scan_visible_symbols,
        "scan_passed_count": len(scan_passed_symbols),
        "scan_passed_symbols": scan_passed_symbols,
        "candidate_visible_count": len(candidate_visible_symbols),
        "candidate_visible_symbols": candidate_visible_symbols,
        "candidate_waiting_count": len(candidate_waiting_symbols),
        "candidate_waiting_symbols": candidate_waiting_symbols,
        "tradable_qualified_count": len(tradable_symbols),
        "tradable_qualified_symbols": tradable_symbols,
        "active_position_count": len(active_position_symbols),
        "transition_count_this_run": len(transition_log),
        "transitions_this_run": list(transition_log),
    }


def summarize_recent_prediction_pool_counts(
    pred_df: pd.DataFrame,
    lookback_hours: int = 168,
) -> Dict[str, Any]:
    if pred_df is None or pred_df.empty or not {"time", "symbol", "current_pool"}.issubset(pred_df.columns):
        return {}

    work = pred_df.copy()
    work["time"] = pd.to_datetime(work["time"], utc=True, errors="coerce")
    work = work.dropna(subset=["time"]).copy()
    if work.empty:
        return {}

    latest_time = work["time"].max()
    cutoff = latest_time - pd.Timedelta(hours=int(lookback_hours))
    work = work[work["time"] >= cutoff].copy()
    if work.empty:
        return {}

    snapshots: List[Dict[str, Any]] = []
    for _, group in work.groupby("time"):
        symbol_count = int(group["symbol"].astype(str).nunique())
        current_pool = group["current_pool"].fillna("").astype(str)
        snapshots.append(
            {
                "scan_visible_count": symbol_count,
                "scan_passed_count": int(group[current_pool.isin({CANDIDATE_POOL, TRADABLE_POOL, ACTIVE_POSITION_POOL})]["symbol"].astype(str).nunique()),
                "candidate_visible_count": int(group[current_pool.isin({CANDIDATE_POOL, TRADABLE_POOL, ACTIVE_POSITION_POOL})]["symbol"].astype(str).nunique()),
                "candidate_waiting_count": int(group[current_pool == CANDIDATE_POOL]["symbol"].astype(str).nunique()),
                "tradable_qualified_count": int(group[current_pool.isin({TRADABLE_POOL, ACTIVE_POSITION_POOL})]["symbol"].astype(str).nunique()),
                "active_position_count": int(group[current_pool == ACTIVE_POSITION_POOL]["symbol"].astype(str).nunique()),
            }
        )

    if not snapshots:
        return {}

    latest_snapshot = snapshots[-1]
    avg_snapshot = {
        key: round(float(np.mean([float(item.get(key, 0) or 0) for item in snapshots])), 2)
        for key in latest_snapshot.keys()
    }
    return {
        "lookback_hours": int(lookback_hours),
        "snapshot_count": int(len(snapshots)),
        "latest": latest_snapshot,
        "average": avg_snapshot,
    }


def summarize_candidate_tradable_conversion(
    pool_state: Dict[str, Any],
    pred_df: Optional[pd.DataFrame] = None,
    gate_records_df: Optional[pd.DataFrame] = None,
    symbol_contexts: Optional[Dict[str, Dict[str, Any]]] = None,
    lookback_hours: int = 168,
) -> Dict[str, Any]:
    pool_state = dict(pool_state or {})
    latest_summary = dict(pool_state.get("last_pool_summary", {}) or {})
    tradable_summary = dict(pool_state.get("last_tradable_summary", {}) or {})
    symbol_contexts = symbol_contexts or {}
    ignore_reason_set = {
        "position_already_open",
    }

    scan_visible_count = int(latest_summary.get("scan_visible_count", 0) or 0)
    scan_passed_count = int(latest_summary.get("scan_passed_count", 0) or 0)
    candidate_visible_count = int(latest_summary.get("candidate_visible_count", 0) or 0)
    candidate_waiting_count = int(latest_summary.get("candidate_waiting_count", 0) or 0)
    tradable_qualified_count = int(latest_summary.get("tradable_qualified_count", 0) or 0)
    active_position_count = int(latest_summary.get("active_position_count", 0) or 0)
    conversion_rate = (
        float(tradable_qualified_count / candidate_visible_count * 100.0)
        if candidate_visible_count > 0
        else None
    )

    blocked_map = dict(tradable_summary.get("blocked_symbols", {}) or {})
    blocked_counter: Counter[str] = Counter()
    per_symbol_recent_gate_counts: Dict[str, Counter[str]] = {}
    if gate_records_df is not None and not gate_records_df.empty and "reject_reason" in gate_records_df.columns:
        gate_work = gate_records_df.copy()
        gate_work = gate_work[~gate_work.get("allow_trade", False).astype(bool)] if "allow_trade" in gate_work.columns else gate_work
        gate_work["symbol"] = gate_work.get("symbol", pd.Series(index=gate_work.index, dtype=object)).fillna("").astype(str)
        gate_work["reject_reason"] = gate_work["reject_reason"].fillna("").astype(str)
        gate_work["reject_reasons"] = gate_work.get("reject_reasons", gate_work["reject_reason"]).fillna("").astype(str)
        for _, row in gate_work.iterrows():
            symbol = str(row.get("symbol") or "")
            reasons = [part for part in str(row.get("reject_reasons") or row.get("reject_reason") or "").split("|") if str(part).strip()]
            normalized_reasons = normalize_overlay_reason_list(reasons, spec=symbol_spec_for_symbol(symbol))
            for reason in normalized_reasons:
                if reason in ignore_reason_set:
                    continue
                blocked_counter[reason] += 1
                per_symbol_recent_gate_counts.setdefault(symbol, Counter())[reason] += 1

    for symbol, reasons in blocked_map.items():
        for reason in normalize_overlay_reason_list(reasons, spec=symbol_spec_for_symbol(symbol)):
            if reason in ignore_reason_set:
                continue
            blocked_counter[reason] += 1

    structural_counter: Counter[str] = Counter()
    timing_counter: Counter[str] = Counter()
    design_counter: Counter[str] = Counter()
    for reason, count in blocked_counter.items():
        lane = str(block_reason_metadata(reason).get("lane") or "none")
        if lane == "structural":
            structural_counter[reason] += int(count)
        elif lane == "design_sensitive":
            design_counter[reason] += int(count)
        elif lane == "timing":
            timing_counter[reason] += int(count)

    mixed_trade_count = 0
    mixed_net_pnl = None
    mixed_early_failure_rate = None
    if gate_records_df is not None and not gate_records_df.empty and "market_state" in gate_records_df.columns:
        mixed_gate = gate_records_df[gate_records_df["market_state"].astype(str) == "mixed"].copy()
        mixed_trade_count = int(len(mixed_gate))

    possible_design_blocks = [
        reason
        for reason, count in design_counter.items()
        if int(count) >= max(3, int(sum(blocked_counter.values()) * 0.18))
        and reason not in {"score_below_mixed_strategy_threshold", "eth_long_continuation_not_clean_enough"}
    ]

    per_symbol_summary: Dict[str, Any] = {}
    for spec in configured_symbol_specs():
        symbol = str(spec["symbol"])
        current_context = symbol_contexts.get(symbol, {})
        current_pool = str(current_context.get("final_pool") or "")
        if not current_pool:
            if symbol in list(latest_summary.get("active_position_symbols", []) or []):
                current_pool = ACTIVE_POSITION_POOL
            elif symbol in list(latest_summary.get("tradable_qualified_symbols", latest_summary.get("tradable_symbols", [])) or []):
                current_pool = TRADABLE_POOL
            elif symbol in list(latest_summary.get("candidate_visible_symbols", latest_summary.get("candidate_symbols", [])) or []):
                current_pool = CANDIDATE_POOL
            else:
                current_pool = MARKET_SCAN_POOL
        current_reasons = normalize_overlay_reason_list(blocked_map.get(symbol, []), spec=spec)
        expected_blocks = [
            reason
            for reason in current_reasons
            if bool(block_reason_metadata(reason, symbol=symbol).get("expected_guardrail", False))
        ]
        timing_blocks = [
            reason
            for reason in current_reasons
            if str(block_reason_metadata(reason, symbol=symbol).get("lane")) in {"timing", "design_sensitive"}
        ]
        historical_top = per_symbol_recent_gate_counts.get(symbol, Counter()).most_common(3)
        assessment = "no_current_tradable_block"
        if current_pool == MARKET_SCAN_POOL:
            assessment = "scan_stage_blocked"
        elif expected_blocks and timing_blocks:
            assessment = "expected_guardrail_plus_extra_timing_blocks"
        elif expected_blocks:
            assessment = "expected_conservative_guardrail"
        elif len(current_reasons) == 1:
            assessment = "single_gate_dominant"
        elif len(current_reasons) > 1:
            assessment = "stacked_timing_filters"
        per_symbol_summary[symbol] = {
            "current_pool": current_pool,
            "latest_blocked_reasons": current_reasons,
            "expected_guardrails": expected_blocks,
            "extra_timing_blocks": timing_blocks,
            "historical_top_blocked_reasons": [f"{reason}={count}" for reason, count in historical_top],
            "assessment": assessment,
        }

    recent_observer_counts = summarize_recent_prediction_pool_counts(
        pred_df if pred_df is not None else pd.DataFrame(),
        lookback_hours=lookback_hours,
    )
    insight = "tradable qualification is still conservative but explainable"
    if candidate_visible_count > 0 and tradable_qualified_count == 0:
        if structural_counter and not timing_counter:
            insight = "tradable_pool stays at 0 mainly because expected guardrails are still active"
        elif timing_counter and not structural_counter:
            insight = "tradable_pool stays at 0 mainly because current timing/quality gates are not clearing"
        else:
            insight = "tradable_pool stays at 0 because expected guardrails and timing-quality gates are stacking"

    return {
        "scan_visible_count": scan_visible_count,
        "scan_passed_count": scan_passed_count,
        "candidate_visible_count": candidate_visible_count,
        "candidate_waiting_count": candidate_waiting_count,
        "tradable_qualified_count": tradable_qualified_count,
        "active_position_count": active_position_count,
        "candidate_to_tradable_conversion_rate": conversion_rate,
        "blocked_reason_rank": dict(blocked_counter.most_common(8)),
        "per_symbol_tradable_block_summary": per_symbol_summary,
        "structural_blocks": dict(structural_counter.most_common(6)),
        "timing_blocks": dict(timing_counter.most_common(6)),
        "possible_design_blocks": possible_design_blocks,
        "recent_observer_pool_counts": recent_observer_counts,
        "insight": insight,
    }


def append_candidate_tradable_conversion_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Candidate -> Tradable Conversion Diagnostics")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  scan_visible_count: {int(summary.get('scan_visible_count', 0) or 0)}")
    lines.append(f"  scan_passed_count: {int(summary.get('scan_passed_count', 0) or 0)}")
    lines.append(f"  candidate_visible_count: {int(summary.get('candidate_visible_count', 0) or 0)}")
    lines.append(f"  candidate_waiting_count: {int(summary.get('candidate_waiting_count', 0) or 0)}")
    lines.append(f"  tradable_qualified_count: {int(summary.get('tradable_qualified_count', 0) or 0)}")
    lines.append(f"  active_position_count: {int(summary.get('active_position_count', 0) or 0)}")
    lines.append(
        f"  candidate_to_tradable_conversion_rate: {fmt_num(summary.get('candidate_to_tradable_conversion_rate'))}%"
    )
    lines.append(f"  blocked_reason_rank: {summarize_block_reason_counter(summary.get('blocked_reason_rank', {}))}")
    lines.append(f"  structural_blocks: {summarize_block_reason_counter(summary.get('structural_blocks', {}), lane='structural')}")
    lines.append(f"  timing_blocks: {summarize_block_reason_counter(summary.get('timing_blocks', {}), lane='timing')}")
    design_blocks = summary.get("possible_design_blocks", [])
    lines.append(f"  possible_design_blocks: {', '.join(design_blocks) if design_blocks else 'none_clear_yet'}")
    recent_counts = summary.get("recent_observer_pool_counts", {})
    if recent_counts:
        latest_observer = recent_counts.get("latest", {})
        avg_observer = recent_counts.get("average", {})
        lines.append(
            "  recent_observer_latest_counts: "
            f"scan={int(latest_observer.get('scan_visible_count', 0) or 0)}, "
            f"candidate={int(latest_observer.get('candidate_visible_count', 0) or 0)}, "
            f"tradable={int(latest_observer.get('tradable_qualified_count', 0) or 0)}"
        )
        lines.append(
            "  recent_observer_avg_counts: "
            f"scan={fmt_num(avg_observer.get('scan_visible_count'))}, "
            f"candidate={fmt_num(avg_observer.get('candidate_visible_count'))}, "
            f"tradable={fmt_num(avg_observer.get('tradable_qualified_count'))}"
        )
    per_symbol = summary.get("per_symbol_tradable_block_summary", {})
    for symbol in [spec["symbol"] for spec in configured_symbol_specs()]:
        item = per_symbol.get(symbol, {})
        lines.append(
            f"  {symbol}: assessment={item.get('assessment') or 'none'}, "
            f"latest_blocks={'|'.join(item.get('latest_blocked_reasons', [])) or 'none'}, "
            f"expected_guardrails={'|'.join(item.get('expected_guardrails', [])) or 'none'}, "
            f"extra_timing_blocks={'|'.join(item.get('extra_timing_blocks', [])) or 'none'}, "
            f"historical_top={','.join(item.get('historical_top_blocked_reasons', [])) or 'none'}"
        )
    lines.append(f"  insight: {summary.get('insight') or 'none'}")
    lines.append("")


def summarize_trade_quality_focus(
    trades_df: pd.DataFrame,
    gate_records_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    score_focus = summarize_score_label_alignment_focus(trades_df)
    mixed_focus = summarize_mixed_state_focus(trades_df, gate_records_df=gate_records_df)
    atr_early_focus = summarize_atr_early_failure_review(trades_df)
    early_failure_focus = summarize_early_failure_audit(trades_df)

    micro_tuning_actions: List[str] = []
    entry_cfg = entry_filter_config()
    if bool(entry_cfg.get("enable_mixed_low_atr_high_score_guard", False)):
        micro_tuning_actions.append("mixed_low_atr_high_score_requires_strong_entry")
    if bool(entry_cfg.get("enable_low_atr_short_extreme_score_guard", False)):
        micro_tuning_actions.append("low_atr_short_extreme_score_requires_strong_entry")

    return {
        "score_noise_flag": bool(score_focus.get("score_noise_flag", False)),
        "score_focus_insight": score_focus.get("insight"),
        "mixed_takeaway": mixed_focus.get("mixed_takeaway"),
        "atr_takeaway": atr_early_focus.get("simple_takeaway"),
        "early_failure_takeaway": early_failure_focus.get("takeaway"),
        "mixed_low_atr_trade_count": int(mixed_focus.get("mixed_low_atr_trade_count", 0) or 0),
        "low_atr_short_trade_count": int(atr_early_focus.get("low_atr_short_trade_count", 0) or 0),
        "high_score_acceptable_count": int(score_focus.get("high_score_acceptable", {}).get("count", 0) or 0),
        "high_score_acceptable_early_failure_rate": score_focus.get("high_score_acceptable", {}).get("early_failure_rate"),
        "micro_tuning_actions": micro_tuning_actions,
    }


def shadow_guard_pf_delta(
    baseline_pf: Optional[float],
    kept_pf: Optional[float],
) -> Optional[float]:
    if baseline_pf is None or kept_pf is None:
        return None
    if math.isinf(float(baseline_pf)) or math.isinf(float(kept_pf)):
        return None
    return float(kept_pf) - float(baseline_pf)


def shadow_guard_evidence_strength(score: int) -> str:
    if score >= 6:
        return "strong"
    if score >= 4:
        return "moderate"
    if score >= 2:
        return "watchlist"
    return "weak"


def summarize_shadow_guard_effect(
    reference_group: pd.DataFrame,
    mask: pd.Series,
    *,
    guard_name: str,
    trigger_basis: str,
    scope_note: str,
    improvement_focus_hint: str,
    already_live_reference: bool = False,
    tag_counts: Optional[Dict[str, int]] = None,
    supporting_notes: Optional[List[str]] = None,
) -> Dict[str, Any]:
    if reference_group.empty:
        return {
            "guard_name": guard_name,
            "trigger_basis": trigger_basis,
            "scope_note": scope_note,
            "improvement_focus_hint": improvement_focus_hint,
            "already_live_reference": already_live_reference,
            "evidence_strength": "unavailable",
            "blocked_trade_count": 0,
        }

    mask_series = mask.reindex(reference_group.index).fillna(False).astype(bool)
    blocked = reference_group[mask_series].copy()
    kept = reference_group[~mask_series].copy()
    baseline_stats = summarize_trade_subset_stats(reference_group)
    blocked_stats = summarize_trade_subset_stats(blocked)
    kept_stats = summarize_trade_subset_stats(kept)

    blocked_count = int(blocked_stats.get("count", 0) or 0)
    reference_count = int(baseline_stats.get("count", 0) or 0)
    blocked_share = (
        float(blocked_count / reference_count * 100.0)
        if reference_count > 0
        else None
    )
    early_failure_improvement = None
    if (
        baseline_stats.get("early_failure_rate") is not None
        and kept_stats.get("early_failure_rate") is not None
    ):
        early_failure_improvement = (
            float(baseline_stats["early_failure_rate"])
            - float(kept_stats["early_failure_rate"])
        )
    net_pnl_change = None
    if (
        baseline_stats.get("net_pnl") is not None
        and kept_stats.get("net_pnl") is not None
    ):
        net_pnl_change = (
            float(kept_stats["net_pnl"])
            - float(baseline_stats["net_pnl"])
        )
    pf_change = shadow_guard_pf_delta(
        baseline_stats.get("profit_factor"),
        kept_stats.get("profit_factor"),
    )

    evidence_score = 0
    blocked_net = blocked_stats.get("net_pnl")
    blocked_pf = blocked_stats.get("profit_factor")
    blocked_early = blocked_stats.get("early_failure_rate")
    baseline_early = baseline_stats.get("early_failure_rate")
    if blocked_count >= 3:
        evidence_score += 1
    if blocked_count >= 5:
        evidence_score += 1
    if blocked_net is not None and float(blocked_net) < 0:
        evidence_score += 2
    if (
        blocked_pf is not None
        and not math.isinf(float(blocked_pf))
        and float(blocked_pf) < 1.0
    ):
        evidence_score += 2
    if blocked_early is not None and float(blocked_early) >= 45.0:
        evidence_score += 2
    if (
        blocked_early is not None
        and baseline_early is not None
        and float(blocked_early) >= float(baseline_early) + 5.0
    ):
        evidence_score += 1
    if early_failure_improvement is not None and float(early_failure_improvement) >= 5.0:
        evidence_score += 1
    if already_live_reference:
        evidence_score += 1

    expected_primary_improvement = improvement_focus_hint
    if (
        early_failure_improvement is not None
        and float(early_failure_improvement) >= 5.0
        and net_pnl_change is not None
        and float(net_pnl_change) >= 0
    ):
        expected_primary_improvement = "early_failure_and_conversion_quality"
    elif early_failure_improvement is not None and float(early_failure_improvement) >= 5.0:
        expected_primary_improvement = "early_failure"
    elif net_pnl_change is not None and float(net_pnl_change) > 0:
        expected_primary_improvement = "conversion_quality"

    return {
        "guard_name": guard_name,
        "trigger_basis": trigger_basis,
        "scope_note": scope_note,
        "improvement_focus_hint": improvement_focus_hint,
        "expected_primary_improvement": expected_primary_improvement,
        "already_live_reference": already_live_reference,
        "reference_trade_count": reference_count,
        "reference_net_pnl": baseline_stats.get("net_pnl"),
        "reference_profit_factor": baseline_stats.get("profit_factor"),
        "reference_early_failure_rate": baseline_stats.get("early_failure_rate"),
        "blocked_trade_count": blocked_count,
        "blocked_trade_share_pct": blocked_share,
        "blocked_net_pnl": blocked_stats.get("net_pnl"),
        "blocked_profit_factor": blocked_stats.get("profit_factor"),
        "blocked_early_failure_rate": blocked_stats.get("early_failure_rate"),
        "kept_trade_count": int(kept_stats.get("count", 0) or 0),
        "kept_net_pnl_after_shadow_block": kept_stats.get("net_pnl"),
        "kept_profit_factor_after_shadow_block": kept_stats.get("profit_factor"),
        "kept_early_failure_rate_after_shadow_block": kept_stats.get("early_failure_rate"),
        "estimated_net_pnl_change_after_shadow_block": net_pnl_change,
        "estimated_profit_factor_change_after_shadow_block": pf_change,
        "estimated_early_failure_improvement": early_failure_improvement,
        "evidence_score": evidence_score,
        "evidence_strength": shadow_guard_evidence_strength(evidence_score),
        "tag_counts": dict(tag_counts or {}),
        "supporting_notes": list(supporting_notes or []),
    }


def summarize_shadow_score_noise_guard(
    trades_df: pd.DataFrame,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty:
        return {}

    reference = work[work["entry_signal_score"] >= 90].copy()
    if reference.empty:
        return {}

    entry_cfg = entry_filter_config()
    candidate_masks: List[Tuple[str, str, pd.Series]] = [
        (
            "score_90_plus_non_strong_continuation_below_strong_band",
            (
                "90+ score with non-strong entry label and continuation score below the "
                "strong long-quality band"
            ),
            (
                reference["entry_quality_label"].astype(str).ne("strong")
                & (
                    reference["continuation_quality_score"]
                    < int(entry_cfg["strong_continuation_quality_min"]) + 12
                )
            ),
        ),
        (
            "score_90_plus_non_strong_low_atr_cluster",
            "90+ score with non-strong entry label inside low ATR conditions",
            (
                reference["entry_quality_label"].astype(str).ne("strong")
                & reference["atr_regime_label"].astype(str).eq("low")
            ),
        ),
        (
            "score_90_plus_non_strong_mixed_cluster",
            "90+ score with non-strong entry label inside mixed market state",
            (
                reference["entry_quality_label"].astype(str).ne("strong")
                & reference["market_state_at_entry"].astype(str).eq("mixed")
            ),
        ),
        (
            "score_90_plus_non_strong_breakout_soft_cluster",
            "90+ score with non-strong entry label and breakout score still below the strong band",
            (
                reference["entry_quality_label"].astype(str).ne("strong")
                & (
                    reference["breakout_quality_score"]
                    < int(entry_cfg["strong_breakout_quality_min"]) + 5
                )
            ),
        ),
    ]

    candidate_results: List[Dict[str, Any]] = []
    for cluster_name, trigger_basis, candidate_mask in candidate_masks:
        result = summarize_shadow_guard_effect(
            reference,
            candidate_mask,
            guard_name="shadow_score_noise_guard",
            trigger_basis=trigger_basis,
            scope_note=cluster_name,
            improvement_focus_hint="conversion_quality",
        )
        result["cluster_name"] = cluster_name
        candidate_results.append(result)

    non_empty = [
        item
        for item in candidate_results
        if int(item.get("blocked_trade_count", 0) or 0) > 0
    ]
    if not non_empty:
        return {}

    selected = max(
        non_empty,
        key=lambda item: (
            int(item.get("evidence_score", 0) or 0),
            -999999.0
            if item.get("estimated_net_pnl_change_after_shadow_block") is None
            else float(item["estimated_net_pnl_change_after_shadow_block"]),
            int(item.get("blocked_trade_count", 0) or 0),
        ),
    )
    selected["evaluated_clusters"] = [
        (
            f"{item.get('cluster_name')}: "
            f"n={int(item.get('blocked_trade_count', 0) or 0)}, "
            f"pnl={fmt_num(item.get('blocked_net_pnl'))}, "
            f"pf={fmt_num(item.get('blocked_profit_factor'))}, "
            f"early_failure={fmt_num(item.get('blocked_early_failure_rate'))}%"
        )
        for item in sorted(
            non_empty,
            key=lambda item: (
                -int(item.get("evidence_score", 0) or 0),
                -(int(item.get("blocked_trade_count", 0) or 0)),
            ),
        )[:3]
    ]
    return selected


def summarize_shadow_long_entry_timing_guard(
    trades_df: pd.DataFrame,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    if work.empty:
        return {}

    reference = work[
        (work["side"].astype(str) == "LONG")
        & (work["entry_signal_score"] >= 90)
    ].copy()
    if reference.empty:
        return {}

    entry_cfg = entry_filter_config()
    entry_reasons = reference.get(
        "entry_reasons",
        pd.Series(index=reference.index, dtype=object),
    ).fillna("").astype(str)
    stretched_entry = (
        (reference["bar_range_atr_at_entry"] >= float(entry_cfg["long_follow_through_max_bar_range_atr"]))
        | (
            reference["two_bar_range_atr_at_entry"]
            >= float(entry_cfg["long_follow_through_max_two_bar_range_atr"])
        )
    )
    follow_through_soft = ~entry_reasons.str.contains(
        "long_mid_follow_through_supportive",
        regex=False,
    )
    continuation_soft = (
        reference["continuation_quality_score"]
        < int(entry_cfg["strong_continuation_quality_min"]) + 12
    )
    breakout_soft = (
        reference["breakout_quality_score"]
        < int(entry_cfg["strong_breakout_quality_min"]) + 5
    )
    mask = stretched_entry | follow_through_soft | (continuation_soft & breakout_soft)
    tag_counts = {
        "stretched_entry": int(stretched_entry.sum()),
        "follow_through_soft": int(follow_through_soft.sum()),
        "continuation_soft": int(continuation_soft.sum()),
        "breakout_soft": int(breakout_soft.sum()),
    }
    supporting_notes = [
        (
            "This shadow guard stays paper-only for now and only tags long 90+ entries "
            "that still look stretched or follow-through soft at entry."
        ),
    ]
    return summarize_shadow_guard_effect(
        reference,
        mask,
        guard_name="shadow_long_entry_timing_guard",
        trigger_basis=(
            "LONG 90+ entries with stretched bar extension, soft follow-through support, "
            "or soft breakout+continuation quality"
        ),
        scope_note="narrow_long_90_plus_timing_risk_cluster",
        improvement_focus_hint="early_failure",
        tag_counts=tag_counts,
        supporting_notes=supporting_notes,
    )


def summarize_shadow_eth_long_hidden_failure_guard(
    trades_df: pd.DataFrame,
    gate_records_df: Optional[pd.DataFrame] = None,
    eth_long_gate_audit_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    work = prepare_trade_analysis(trades_df)
    eth_long_actual = work[
        (work.get("symbol", pd.Series(index=work.index, dtype=object)).astype(str) == "ETH/USDT:USDT")
        & (work.get("side", pd.Series(index=work.index, dtype=object)).astype(str) == "LONG")
    ].copy() if not work.empty else pd.DataFrame()
    eth_actual_stats = summarize_trade_subset_stats(eth_long_actual)
    eth_gate_summary = summarize_eth_long_gate_impact_review(
        gate_records_df if gate_records_df is not None else pd.DataFrame(),
        eth_long_gate_audit_df if eth_long_gate_audit_df is not None else pd.DataFrame(),
    )
    audit_work = prepare_trade_analysis(
        eth_long_gate_audit_df if eth_long_gate_audit_df is not None else pd.DataFrame()
    )
    if not audit_work.empty and "audit_block_reason" in audit_work.columns:
        audit_work = audit_work[
            audit_work["audit_block_reason"].astype(str) == "eth_long_continuation_not_clean_enough"
        ].copy()

    if audit_work.empty:
        return {
            "guard_name": "shadow_eth_long_hidden_failure_guard",
            "trigger_basis": "ETH long hidden-failure cluster from Gate Impact Review",
            "scope_note": "requires_backtest_eth_long_gate_audit",
            "already_live_reference": True,
            "reference_trade_count": int(eth_actual_stats.get("count", 0) or 0),
            "reference_net_pnl": eth_actual_stats.get("net_pnl"),
            "reference_profit_factor": eth_actual_stats.get("profit_factor"),
            "reference_early_failure_rate": eth_actual_stats.get("early_failure_rate"),
            "blocked_trade_count": 0,
            "evidence_strength": "unavailable",
            "supporting_notes": [
                "Observer-only context does not have the ETH long audit cluster; rerun backtest to refresh this shadow reference.",
            ],
        }

    blocked_stats = summarize_trade_subset_stats(audit_work)
    delta_vs_actual_early = None
    if (
        eth_actual_stats.get("early_failure_rate") is not None
        and blocked_stats.get("early_failure_rate") is not None
    ):
        delta_vs_actual_early = (
            float(blocked_stats["early_failure_rate"])
            - float(eth_actual_stats["early_failure_rate"])
        )
    delta_vs_actual_pnl = None
    if (
        eth_actual_stats.get("avg_pnl") is not None
        and blocked_stats.get("avg_pnl") is not None
    ):
        delta_vs_actual_pnl = (
            float(blocked_stats["avg_pnl"])
            - float(eth_actual_stats["avg_pnl"])
        )
    evidence_score = 0
    if int(blocked_stats.get("count", 0) or 0) >= 3:
        evidence_score += 1
    if int(blocked_stats.get("count", 0) or 0) >= 5:
        evidence_score += 1
    if blocked_stats.get("net_pnl") is not None and float(blocked_stats["net_pnl"]) < 0:
        evidence_score += 2
    if (
        blocked_stats.get("profit_factor") is not None
        and not math.isinf(float(blocked_stats["profit_factor"]))
        and float(blocked_stats["profit_factor"]) < 1.0
    ):
        evidence_score += 2
    if blocked_stats.get("early_failure_rate") is not None and float(blocked_stats["early_failure_rate"]) >= 55.0:
        evidence_score += 2
    if delta_vs_actual_early is not None and float(delta_vs_actual_early) >= 10.0:
        evidence_score += 1

    return {
        "guard_name": "shadow_eth_long_hidden_failure_guard",
        "trigger_basis": (
            "ETH long hidden-failure cluster already identified by the narrow "
            "continuation cleanliness audit"
        ),
        "scope_note": "existing_eth_long_hidden_failure_reference_cluster",
        "already_live_reference": True,
        "expected_primary_improvement": "eth_long_hidden_failure_prevention",
        "reference_trade_count": int(eth_actual_stats.get("count", 0) or 0),
        "reference_net_pnl": eth_actual_stats.get("net_pnl"),
        "reference_profit_factor": eth_actual_stats.get("profit_factor"),
        "reference_early_failure_rate": eth_actual_stats.get("early_failure_rate"),
        "blocked_trade_count": int(blocked_stats.get("count", 0) or 0),
        "blocked_trade_share_pct": None,
        "blocked_net_pnl": blocked_stats.get("net_pnl"),
        "blocked_profit_factor": blocked_stats.get("profit_factor"),
        "blocked_early_failure_rate": blocked_stats.get("early_failure_rate"),
        "kept_trade_count": int(eth_actual_stats.get("count", 0) or 0),
        "kept_net_pnl_after_shadow_block": eth_actual_stats.get("net_pnl"),
        "kept_profit_factor_after_shadow_block": eth_actual_stats.get("profit_factor"),
        "kept_early_failure_rate_after_shadow_block": eth_actual_stats.get("early_failure_rate"),
        "estimated_net_pnl_change_after_shadow_block": None,
        "estimated_profit_factor_change_after_shadow_block": None,
        "estimated_early_failure_improvement": delta_vs_actual_early,
        "delta_vs_actual_eth_long_avg_pnl": delta_vs_actual_pnl,
        "evidence_score": evidence_score,
        "evidence_strength": shadow_guard_evidence_strength(evidence_score),
        "supporting_notes": [
            str(eth_gate_summary.get("simple_takeaway") or "ETH long audit still needs more data."),
            "This stays separate from the real warning streak because it is only an audit reference cluster.",
        ],
    }


def summarize_shadow_paper_guard_suite(
    trades_df: pd.DataFrame,
    gate_records_df: Optional[pd.DataFrame] = None,
    eth_long_gate_audit_df: Optional[pd.DataFrame] = None,
) -> Dict[str, Any]:
    score_noise = summarize_shadow_score_noise_guard(trades_df)
    long_timing = summarize_shadow_long_entry_timing_guard(trades_df)
    eth_hidden = summarize_shadow_eth_long_hidden_failure_guard(
        trades_df,
        gate_records_df=gate_records_df,
        eth_long_gate_audit_df=eth_long_gate_audit_df,
    )
    guards = {
        "shadow_score_noise_guard": score_noise,
        "shadow_long_entry_timing_guard": long_timing,
        "shadow_eth_long_hidden_failure_guard": eth_hidden,
    }
    available = [
        item
        for item in guards.values()
        if int(item.get("blocked_trade_count", 0) or 0) > 0
    ]
    strongest = max(
        available,
        key=lambda item: (
            int(item.get("evidence_score", 0) or 0),
            int(item.get("blocked_trade_count", 0) or 0),
        ),
        default={},
    )
    promotion_candidates = [
        item
        for item in available
        if not bool(item.get("already_live_reference", False))
    ]
    best_promotion = max(
        promotion_candidates,
        key=lambda item: (
            int(item.get("evidence_score", 0) or 0),
            -999999.0
            if item.get("estimated_net_pnl_change_after_shadow_block") is None
            else float(item["estimated_net_pnl_change_after_shadow_block"]),
        ),
        default={},
    )
    readiness_note = "shadow_evidence_still_too_thin_for_real_fix"
    if best_promotion:
        if str(best_promotion.get("evidence_strength") or "") in {"strong", "moderate"}:
            readiness_note = (
                "shadow_evidence_is_strong_enough_for_a_very_small_real_fix_candidate_"
                "but_should_still_stay_paper_only_until_reviewed"
            )
        else:
            readiness_note = "keep_this_as_shadow_only_until_more_samples_arrive"

    return {
        "guards": guards,
        "strongest_shadow_evidence": strongest.get("guard_name") or "none",
        "strongest_shadow_evidence_strength": strongest.get("evidence_strength") or "none",
        "best_real_promotion_candidate": best_promotion.get("guard_name") or "none",
        "best_real_promotion_scope": best_promotion.get("scope_note") or "none",
        "best_real_promotion_expected_improvement": (
            best_promotion.get("expected_primary_improvement") or "none"
        ),
        "promotion_readiness_note": readiness_note,
    }


def append_shadow_paper_guard_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Shadow / Paper Guard Monitor")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    guards = dict(summary.get("guards", {}) or {})
    for key in [
        "shadow_score_noise_guard",
        "shadow_long_entry_timing_guard",
        "shadow_eth_long_hidden_failure_guard",
    ]:
        item = dict(guards.get(key, {}) or {})
        if not item:
            continue
        lines.append(f"[{key}]")
        lines.append(f"- trigger_basis: {item.get('trigger_basis') or 'none'}")
        lines.append(f"- scope_note: {item.get('scope_note') or 'none'}")
        lines.append(f"- already_live_reference: {yes_no(bool(item.get('already_live_reference', False)))}")
        lines.append(
            f"- blocked_trade_count: {int(item.get('blocked_trade_count', 0) or 0)}"
            + (
                f" ({fmt_num(item.get('blocked_trade_share_pct'))}% of reference)"
                if item.get("blocked_trade_share_pct") is not None
                else ""
            )
        )
        lines.append(
            f"- blocked_hypothetical: net_pnl={fmt_num(item.get('blocked_net_pnl'))}, "
            f"pf={fmt_num(item.get('blocked_profit_factor'))}, "
            f"early_failure_rate={fmt_num(item.get('blocked_early_failure_rate'))}%"
        )
        lines.append(
            f"- reference_after_shadow_block: n={int(item.get('kept_trade_count', 0) or 0)}, "
            f"net_pnl={fmt_num(item.get('kept_net_pnl_after_shadow_block'))}, "
            f"pf={fmt_num(item.get('kept_profit_factor_after_shadow_block'))}, "
            f"early_failure_rate={fmt_num(item.get('kept_early_failure_rate_after_shadow_block'))}%"
        )
        lines.append(
            f"- estimated_change_if_shadow_only: net_pnl={fmt_num(item.get('estimated_net_pnl_change_after_shadow_block'))}, "
            f"pf={fmt_num(item.get('estimated_profit_factor_change_after_shadow_block'))}, "
            f"early_failure={fmt_num(item.get('estimated_early_failure_improvement'))}%"
        )
        lines.append(f"- expected_primary_improvement: {item.get('expected_primary_improvement') or item.get('improvement_focus_hint') or 'none'}")
        lines.append(f"- evidence_strength: {item.get('evidence_strength') or 'none'}")
        tag_counts = item.get("tag_counts", {})
        if tag_counts:
            tag_text = ", ".join(f"{tag}={count}" for tag, count in tag_counts.items())
            lines.append(f"- tag_counts: {tag_text}")
        evaluated = item.get("evaluated_clusters", [])
        if evaluated:
            lines.append(f"- evaluated_clusters: {' | '.join(evaluated)}")
        notes = item.get("supporting_notes", [])
        if notes:
            lines.append(f"- note: {' | '.join(str(note) for note in notes)}")

    lines.append(
        f"  strongest_shadow_evidence: {summary.get('strongest_shadow_evidence') or 'none'} "
        f"({summary.get('strongest_shadow_evidence_strength') or 'none'})"
    )
    lines.append(f"  best_real_promotion_candidate: {summary.get('best_real_promotion_candidate') or 'none'}")
    lines.append(f"  best_real_promotion_scope: {summary.get('best_real_promotion_scope') or 'none'}")
    lines.append(
        f"  best_real_promotion_expected_improvement: "
        f"{summary.get('best_real_promotion_expected_improvement') or 'none'}"
    )
    lines.append(f"  promotion_readiness_note: {summary.get('promotion_readiness_note') or 'none'}")
    lines.append("")


def append_trade_quality_focus_block(
    lines: List[str],
    summary: Dict[str, Any],
) -> None:
    lines.append("Trade Quality Focus")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  score_noise_flag: {yes_no(bool(summary.get('score_noise_flag', False)))}")
    lines.append(f"  score_focus_insight: {summary.get('score_focus_insight') or 'none'}")
    lines.append(
        f"  high_score_acceptable_count: {int(summary.get('high_score_acceptable_count', 0) or 0)} "
        f"(early_failure_rate={fmt_num(summary.get('high_score_acceptable_early_failure_rate'))}%)"
    )
    lines.append(
        f"  mixed_low_atr_trade_count: {int(summary.get('mixed_low_atr_trade_count', 0) or 0)}, "
        f"low_atr_short_trade_count: {int(summary.get('low_atr_short_trade_count', 0) or 0)}"
    )
    lines.append(f"  mixed_takeaway: {summary.get('mixed_takeaway') or 'none'}")
    lines.append(f"  atr_takeaway: {summary.get('atr_takeaway') or 'none'}")
    lines.append(f"  early_failure_takeaway: {summary.get('early_failure_takeaway') or 'none'}")
    lines.append(
        f"  trial_micro_tuning: {', '.join(summary.get('micro_tuning_actions', [])) or 'diagnostic_only'}"
    )
    lines.append("")


def apply_multi_asset_pool_overlay(
    scan_results: List[Dict[str, Any]],
    analysis_trades_df: pd.DataFrame,
    pred_df: Optional[pd.DataFrame] = None,
    gate_records_df: Optional[pd.DataFrame] = None,
    news_context_by_symbol: Optional[Dict[str, Dict[str, Any]]] = None,
    eth_long_gate_audit_df: Optional[pd.DataFrame] = None,
    persist_state_store: bool = True,
) -> Dict[str, Any]:
    pred_df = pred_df if pred_df is not None else read_csv_safe(PREDICTION_LOG)
    gate_records_df = gate_records_df if gate_records_df is not None else pd.DataFrame()
    news_context_by_symbol = news_context_by_symbol or {}
    store = upgrade_state_store_structure(load_state_store())

    profile_summary = summarize_strategy_profile_layer(analysis_trades_df, pred_df=pred_df)
    factor_health_summary = summarize_layered_factor_health(
        analysis_trades_df,
        pred_df=pred_df,
        gate_records_df=gate_records_df,
        eth_long_gate_audit_df=eth_long_gate_audit_df,
    )
    graduation_summary = summarize_graduation_status(
        analysis_trades_df,
        pred_df=pred_df,
        factor_health_summary=factor_health_summary,
    )
    raw_snapshots = [
        scan_input_snapshot(result, news_context=news_context_by_symbol.get(result["symbol"], {}))
        for result in scan_results
    ]
    evaluated_scan = evaluate_market_scan_snapshots(raw_snapshots)
    symbol_contexts: Dict[str, Dict[str, Any]] = {}

    for result in scan_results:
        symbol = str(result["symbol"])
        scan_snapshot = dict(evaluated_scan.get(symbol, {}))
        profile_item = profile_summary.get("symbols", {}).get(symbol, default_symbol_profile_status())
        factor_item = factor_health_summary.get("symbols", {}).get(symbol, default_symbol_factor_health_status())
        graduation_item = graduation_summary.get("symbols", {}).get(symbol, default_graduation_status_for_spec(result["symbol_spec"]))
        tradable_snapshot = evaluate_tradable_snapshot(
            result,
            scan_snapshot=scan_snapshot,
            profile_item=profile_item,
            factor_item=factor_item,
            graduation_item=graduation_item,
        )
        final_pool = (
            TRADABLE_POOL
            if bool(tradable_snapshot.get("tradable_flag", False))
            else CANDIDATE_POOL
            if bool(scan_snapshot.get("candidate_flag", False))
            else MARKET_SCAN_POOL
        )
        pool_enter_reason = (
            tradable_snapshot.get("pool_enter_reason")
            if final_pool in {CANDIDATE_POOL, TRADABLE_POOL}
            else scan_snapshot.get("pool_enter_reason") or "pool_pending"
        )
        pool_enter_reason = normalize_overlay_reason(
            pool_enter_reason,
            spec=result["symbol_spec"],
            graduation_status=graduation_item,
        ) or "pool_pending"
        last_pool_reject_reason = normalize_overlay_reason(
            tradable_snapshot.get("last_pool_reject_reason")
            if final_pool == CANDIDATE_POOL
            else scan_snapshot.get("last_pool_reject_reason"),
            spec=result["symbol_spec"],
            graduation_status=graduation_item,
        )
        symbol_contexts[symbol] = {
            "symbol": symbol,
            "result": result,
            "scan_snapshot": scan_snapshot,
            "tradable_snapshot": tradable_snapshot,
            "profile_item": profile_item,
            "factor_item": factor_item,
            "graduation_item": graduation_item,
            "news_context": dict(news_context_by_symbol.get(symbol, {}) or {}),
            "final_pool": final_pool,
            "pool_enter_reason": pool_enter_reason,
            "last_pool_reject_reason": last_pool_reject_reason,
        }

    scheduler_plan = build_scheduler_plan(symbol_contexts)
    active_symbol = str(scheduler_plan.get("selected_symbol") or "")
    active_pool_symbols = [
        symbol
        for symbol, context in symbol_contexts.items()
        if bool(context["result"]["state"].get("open_position"))
    ]
    if not active_pool_symbols and active_symbol and bool(scheduler_plan.get("allow_active_position_pool", False)):
        active_pool_symbols = [active_symbol]

    transition_log: List[Dict[str, Any]] = []
    now_text = utc_now_str()
    pool_state = default_pool_state()
    preview_lookup: Dict[str, Dict[str, Any]] = {}

    for symbol, context in symbol_contexts.items():
        state = upgrade_symbol_state_structure(context["result"]["state"], spec=context["result"]["symbol_spec"])
        previous_pool = str(state.get("current_pool") or MARKET_SCAN_POOL)
        final_pool = ACTIVE_POSITION_POOL if symbol in active_pool_symbols else context["final_pool"]
        pool_enter_reason = (
            "scheduler_selected_for_active_position_pool"
            if final_pool == ACTIVE_POSITION_POOL and symbol == active_symbol and not state.get("open_position")
            else "legacy_open_position_shadow_retained"
            if final_pool == ACTIVE_POSITION_POOL and bool(state.get("open_position"))
            else context["pool_enter_reason"]
        )
        pool_enter_reason = normalize_overlay_reason(
            pool_enter_reason,
            spec=context["result"]["symbol_spec"],
            graduation_status=context["graduation_item"],
        ) or "pool_pending"
        last_pool_reject_reason = context["last_pool_reject_reason"]

        state["symbol"] = symbol
        state["enabled"] = bool(context["result"]["symbol_spec"].get("enabled", True))
        state["scan_rank"] = int(context["scan_snapshot"].get("scan_rank", state.get("scan_rank", 999)) or 999)
        state["coin_class"] = str(context["scan_snapshot"].get("coin_class") or state.get("coin_class") or "candidate")
        state["current_pool"] = final_pool
        state["pool_enter_reason"] = pool_enter_reason
        state["last_pool_reject_reason"] = last_pool_reject_reason
        state["lifecycle_stage"] = str(context["graduation_item"].get("coin", {}).get("stage") or state.get("lifecycle_stage") or "observing")
        state["policy_snapshot"] = symbol_policy_snapshot_for_spec(
            context["result"]["symbol_spec"],
            graduation_status=context["graduation_item"],
        )
        state["profile_status"] = merge_nested_dict(default_symbol_profile_status(), context["profile_item"])
        state["factor_health_status"] = merge_nested_dict(default_symbol_factor_health_status(), context["factor_item"])
        state["graduation_status"] = merge_nested_dict(default_graduation_status_for_spec(context["result"]["symbol_spec"]), context["graduation_item"])
        state["risk_layer_status"] = merge_nested_dict(
            default_symbol_risk_layer_status(),
            context["tradable_snapshot"].get("risk_layer", {}),
        )
        state["last_scan_snapshot"] = dict(context["scan_snapshot"])
        state["last_tradable_snapshot"] = dict(context["tradable_snapshot"])
        state["last_scheduler_snapshot"] = next(
            (
                item for item in scheduler_plan.get("candidate_rankings", [])
                if str(item.get("symbol")) == symbol
            ),
            {},
        )

        if previous_pool != final_pool:
            state["last_pool_transition_time"] = now_text
            entry = {
                "transition_time": now_text,
                "symbol": symbol,
                "from_pool": previous_pool,
                "to_pool": final_pool,
                "reason": pool_enter_reason,
                "reject_reason": last_pool_reject_reason,
            }
            transition_log.append(entry)
            state.setdefault("pool_transition_log", [])
            state["pool_transition_log"] = list(state.get("pool_transition_log", []) or [])[-(POOL_TRANSITION_LOG_LIMIT - 1):] + [entry]
        else:
            state.setdefault("pool_transition_log", [])
            state["pool_transition_log"] = list(state.get("pool_transition_log", []) or [])[-POOL_TRANSITION_LOG_LIMIT:]

        enriched_preview = enrich_trade_plan_preview_with_scheduler(
            state.get("latest_trade_plan_preview") or context["result"].get("bar_meta", {}).get("trade_plan_preview", {}) or {},
            merge_nested_dict(context, {"final_pool": final_pool, "pool_enter_reason": pool_enter_reason}),
            scheduler_plan,
        )
        preview_lookup[symbol] = dict(enriched_preview)
        state["latest_trade_plan_preview"] = enriched_preview
        context["result"].setdefault("bar_meta", {})
        context["result"]["bar_meta"]["trade_plan_preview"] = enriched_preview
        context["result"]["state"] = state
        store["symbol_states"][symbol] = state

        member_entry = build_pool_member_entry(
            symbol,
            merge_nested_dict(context, {"final_pool": final_pool, "pool_enter_reason": pool_enter_reason}),
        )
        pool_state[MARKET_SCAN_POOL].append(member_entry)
        if final_pool in {CANDIDATE_POOL, TRADABLE_POOL, ACTIVE_POSITION_POOL}:
            pool_state[CANDIDATE_POOL].append(member_entry)
        if final_pool in {TRADABLE_POOL, ACTIVE_POSITION_POOL}:
            pool_state[TRADABLE_POOL].append(member_entry)
        if final_pool == ACTIVE_POSITION_POOL:
            pool_state[ACTIVE_POSITION_POOL].append(member_entry)

    existing_transition_log = list(store.get("pool_state", {}).get("pool_transition_log", []) or [])
    keep_count = max(0, POOL_TRANSITION_LOG_LIMIT - len(transition_log))
    pool_state["pool_transition_log"] = existing_transition_log[-keep_count:] + transition_log
    pool_state["pool_transition_log"] = pool_state["pool_transition_log"][-POOL_TRANSITION_LOG_LIMIT:]
    pool_state["last_updated"] = now_text
    pool_state["last_scan_summary"] = {
        "scan_visible_symbols": [symbol for symbol in symbol_contexts.keys()],
        "candidate_symbols": [symbol for symbol, context in symbol_contexts.items() if bool(context["scan_snapshot"].get("candidate_flag", False))],
        "scan_passed_symbols": [symbol for symbol, context in symbol_contexts.items() if bool(context["scan_snapshot"].get("candidate_flag", False))],
        "rejected_symbols": {
            symbol: context["scan_snapshot"].get("scan_reject_reasons", [])
            for symbol, context in symbol_contexts.items()
            if not bool(context["scan_snapshot"].get("candidate_flag", False))
        },
    }
    pool_state["last_tradable_summary"] = {
        "candidate_visible_symbols": [
            symbol
            for symbol, context in symbol_contexts.items()
            if str(context["final_pool"]) in {CANDIDATE_POOL, TRADABLE_POOL, ACTIVE_POSITION_POOL}
        ],
        "candidate_waiting_symbols": [
            symbol
            for symbol, context in symbol_contexts.items()
            if str(context["final_pool"]) == CANDIDATE_POOL
        ],
        "tradable_symbols": [symbol for symbol, context in symbol_contexts.items() if bool(context["tradable_snapshot"].get("tradable_flag", False))],
        "tradable_qualified_symbols": [symbol for symbol, context in symbol_contexts.items() if bool(context["tradable_snapshot"].get("tradable_flag", False))],
        "blocked_symbols": {
            symbol: context["tradable_snapshot"].get("reject_reasons", [])
            for symbol, context in symbol_contexts.items()
            if str(context["final_pool"]) == CANDIDATE_POOL
        },
    }
    focus_symbol = str(
        scheduler_plan.get("selected_symbol")
        or (scheduler_plan.get("candidate_rankings", [{}])[0].get("symbol") if scheduler_plan.get("candidate_rankings") else "")
        or ""
    )
    scheduler_plan["focus_symbol"] = focus_symbol or None
    scheduler_plan["focus_trade_plan_preview"] = dict(preview_lookup.get(focus_symbol, {}) or {})
    pool_state["last_scheduler_plan"] = scheduler_plan
    pool_state["last_pool_summary"] = build_pool_summary_payload(symbol_contexts, pool_state, transition_log)
    conversion_diagnostics = summarize_candidate_tradable_conversion(
        pool_state,
        pred_df=pred_df,
        gate_records_df=gate_records_df,
        symbol_contexts=symbol_contexts,
    )
    trade_quality_focus = summarize_trade_quality_focus(
        analysis_trades_df,
        gate_records_df=gate_records_df,
    )
    shadow_paper_guard_summary = summarize_shadow_paper_guard_suite(
        analysis_trades_df,
        gate_records_df=gate_records_df,
        eth_long_gate_audit_df=eth_long_gate_audit_df,
    )

    store["pool_state"] = pool_state
    if persist_state_store:
        with open(STATE_FILE, "w", encoding="utf-8") as f:
            json.dump(store, f, ensure_ascii=False, indent=2)
        update_prediction_log_with_pool_overlay(scan_results, symbol_contexts, scheduler_plan)
    return {
        "pool_state": pool_state,
        "symbol_contexts": symbol_contexts,
        "profile_summary": profile_summary,
        "factor_health_summary": factor_health_summary,
        "graduation_summary": graduation_summary,
        "scheduler_plan": scheduler_plan,
        "conversion_diagnostics": conversion_diagnostics,
        "trade_quality_focus": trade_quality_focus,
        "shadow_paper_guard_summary": shadow_paper_guard_summary,
        "state_store": store,
    }


def append_four_pool_summary_block(
    lines: List[str],
    pool_state: Dict[str, Any],
) -> None:
    lines.append("Four-Pool Summary")
    if not pool_state:
        lines.append("  none")
        lines.append("")
        return

    summary = dict(pool_state.get("last_pool_summary", {}) or {})
    scan_summary = dict(pool_state.get("last_scan_summary", {}) or {})
    tradable_summary = dict(pool_state.get("last_tradable_summary", {}) or {})
    lines.append(f"  scan_visible_count: {int(summary.get('scan_visible_count', summary.get('market_scan_pool_count', 0)) or 0)}")
    lines.append(f"  scan_passed_count: {int(summary.get('scan_passed_count', summary.get('candidate_pool_count', 0)) or 0)}")
    lines.append(f"  candidate_visible_count: {int(summary.get('candidate_visible_count', summary.get('candidate_pool_count', 0)) or 0)}")
    lines.append(f"  candidate_waiting_count: {int(summary.get('candidate_waiting_count', 0) or 0)}")
    lines.append(f"  tradable_qualified_count: {int(summary.get('tradable_qualified_count', summary.get('tradable_pool_count', 0)) or 0)}")
    lines.append(f"  active_position_count: {int(summary.get('active_position_count', summary.get('active_position_pool_count', 0)) or 0)}")
    lines.append(f"  scan_visible_symbols: {', '.join(summary.get('scan_visible_symbols', summary.get('market_scan_symbols', []))) or 'none'}")
    lines.append(f"  scan_passed_symbols: {', '.join(summary.get('scan_passed_symbols', scan_summary.get('scan_passed_symbols', []))) or 'none'}")
    lines.append(f"  candidate_visible_symbols: {', '.join(summary.get('candidate_visible_symbols', summary.get('candidate_symbols', []))) or 'none'}")
    lines.append(f"  candidate_waiting_symbols: {', '.join(summary.get('candidate_waiting_symbols', tradable_summary.get('candidate_waiting_symbols', []))) or 'none'}")
    lines.append(f"  tradable_symbols: {', '.join(summary.get('tradable_qualified_symbols', summary.get('tradable_symbols', []))) or 'none'}")
    lines.append(f"  active_position_symbols: {', '.join(summary.get('active_position_symbols', [])) or 'none'}")
    lines.append(f"  scan_rejected_symbols: {format_symbol_reason_map(scan_summary.get('rejected_symbols', {}))}")
    lines.append(f"  candidate_waiting_reasons: {format_symbol_reason_map(tradable_summary.get('blocked_symbols', {}))}")
    lines.append(f"  transition_count_this_run: {int(summary.get('transition_count_this_run', 0) or 0)}")
    recent_transitions = list(summary.get("transitions_this_run", []) or [])[-4:]
    if recent_transitions:
        for item in recent_transitions:
            lines.append(
                f"  transition_this_run: {item.get('symbol')} {item.get('from_pool')} -> {item.get('to_pool')} "
                f"reason={item.get('reason') or 'none'} reject={item.get('reject_reason') or 'none'}"
            )
    lines.append("")


def append_dynamic_scheduler_plan_block(
    lines: List[str],
    scheduler_plan: Dict[str, Any],
) -> None:
    lines.append("Dynamic Multi-Symbol Trade Plan")
    if not scheduler_plan:
        lines.append("  none")
        lines.append("")
        return

    lines.append(f"  decision: {scheduler_plan.get('decision') or 'none'}")
    lines.append(f"  decision_reason: {scheduler_plan.get('decision_reason') or 'none'}")
    lines.append(f"  selected_symbol: {scheduler_plan.get('selected_symbol') or 'today_no_trade'}")
    lines.append(f"  selected_direction: {scheduler_plan.get('selected_direction') or 'NONE'}")
    lines.append(f"  selected_market_state: {scheduler_plan.get('selected_market_state') or 'none'}")
    lines.append(f"  allow_active_position_pool: {yes_no(bool(scheduler_plan.get('allow_active_position_pool', False)))}")
    lines.append(f"  active_position_conflict_count: {int(scheduler_plan.get('active_position_conflict_count', 0) or 0)}")
    focus_symbol = str(scheduler_plan.get("focus_symbol") or scheduler_plan.get("selected_symbol") or "")
    focus_preview = dict(scheduler_plan.get("focus_trade_plan_preview", {}) or {})
    if focus_symbol:
        lines.append(f"  focus_symbol: {focus_symbol}")
    lines.extend(format_trade_plan_execution_lines(focus_preview, prefix="  "))
    for item in scheduler_plan.get("candidate_rankings", [])[:5]:
        lines.append(
            f"  rank#{int(item.get('rank', 0) or 0)} {item.get('symbol')}: "
            f"direction={item.get('direction')}, market={item.get('market_state')}, "
            f"pool={item.get('current_pool') or 'none'}, "
            f"tradable={yes_no(bool(item.get('tradable_flag', False)))}, "
            f"score={fmt_num(item.get('scheduler_score'))}, "
            f"lifecycle={item.get('lifecycle_stage')}, "
            f"factor_health={item.get('factor_health_status')}, "
            f"not_selected_reason={item.get('not_selected_reason') or 'selected'}, "
            f"primary_risks={'|'.join(item.get('primary_risks', [])) or 'none'}"
        )
    lines.append("")


def append_graduation_status_block(
    lines: List[str],
    graduation_summary: Dict[str, Any],
) -> None:
    lines.append("Lifecycle & Graduation Summary")
    if not graduation_summary:
        lines.append("  none")
        lines.append("")
        return

    for spec in configured_symbol_specs():
        symbol = str(spec["symbol"])
        item = graduation_summary.get("symbols", {}).get(symbol, {})
        coin = item.get("coin", {})
        policy_posture = effective_policy_posture_for_spec(spec, graduation_status=item)
        policy_locks = list(item.get("policy_lock_reasons", []) or conservative_policy_lock_reasons(spec))
        lines.append(
            f"  {symbol}: coin_stage={coin.get('stage')}, "
            f"LONG={item.get('directions', {}).get('LONG', {}).get('stage')}, "
            f"SHORT={item.get('directions', {}).get('SHORT', {}).get('stage')}, "
            f"trend={item.get('regimes', {}).get('trend', {}).get('stage')}, "
            f"mixed={item.get('regimes', {}).get('mixed', {}).get('stage')}, "
            f"policy_posture={policy_posture or 'none'}, "
            f"policy_locks={'|'.join(policy_locks) or 'none'}"
        )
    lines.append(f"  insight: {graduation_summary.get('insight') or 'none'}")
    lines.append("")


def append_strategy_profile_layer_block(
    lines: List[str],
    profile_summary: Dict[str, Any],
) -> None:
    lines.append("Strategy Profile Layer")
    if not profile_summary:
        lines.append("  none")
        lines.append("")
        return

    for spec in configured_symbol_specs():
        symbol = str(spec["symbol"])
        item = profile_summary.get("symbols", {}).get(symbol, {})
        lines.append(
            f"  {symbol}: status={item.get('status')}, "
            f"samples={int(item.get('sample_count', 0) or 0)}, "
            f"win_rate={fmt_num(item.get('win_rate'))}%, "
            f"net_pnl={fmt_num(item.get('net_pnl'))}, "
            f"profit_factor={fmt_num(item.get('profit_factor'))}, "
            f"early_failure_rate={fmt_num(item.get('early_failure_rate'))}%, "
            f"max_drawdown_pct={fmt_num(item.get('max_drawdown_pct'))}%, "
            f"preferred_directions={','.join(item.get('preferred_directions', [])) or 'none'}, "
            f"preferred_regimes={','.join(item.get('preferred_regimes', [])) or 'none'}, "
            f"common_reject_reasons={'|'.join(item.get('common_reject_reasons', [])) or 'none'}"
        )
    lines.append(f"  insight: {profile_summary.get('insight') or 'none'}")
    lines.append("")


def append_layered_factor_health_block(
    lines: List[str],
    factor_health_summary: Dict[str, Any],
) -> None:
    lines.append("Layered Factor Health")
    if not factor_health_summary:
        lines.append("  none")
        lines.append("")
        return

    lines.append(
        f"  global_status: {factor_health_summary.get('status') or 'healthy'} "
        f"(top_issue={factor_health_summary.get('top_issue') or 'none'})"
    )
    for spec in configured_symbol_specs():
        symbol = str(spec["symbol"])
        item = factor_health_summary.get("symbols", {}).get(symbol, {})
        lines.append(
            f"  {symbol}: coin={item.get('coin', {}).get('status')}, "
            f"LONG={item.get('directions', {}).get('LONG', {}).get('status')}, "
            f"SHORT={item.get('directions', {}).get('SHORT', {}).get('status')}, "
            f"trend={item.get('regimes', {}).get('trend', {}).get('status')}, "
            f"mixed={item.get('regimes', {}).get('mixed', {}).get('status')}, "
            f"range={item.get('regimes', {}).get('range', {}).get('status')}, "
            f"summary={item.get('summary') or 'none'}"
        )
    lines.append("")


def summarize_cross_performance(
    trades_df: pd.DataFrame,
    primary_col: str,
    secondary_col: str,
    primary_order: List[str],
    secondary_order: List[str],
) -> Dict[str, Dict[str, Optional[float]]]:
    work = prepare_trade_analysis(trades_df)
    if work.empty or primary_col not in work.columns or secondary_col not in work.columns:
        return {}

    summary: Dict[str, Dict[str, Optional[float]]] = {}
    for primary in primary_order:
        for secondary in secondary_order:
            group = work[(work[primary_col].astype(str) == str(primary)) & (work[secondary_col].astype(str) == str(secondary))]
            pnl = pd.to_numeric(group.get("net_pnl"), errors="coerce").dropna()
            key = f"{primary} x {secondary}"
            if len(group) == 0 or len(pnl) == 0:
                summary[key] = {
                    "count": 0,
                    "win_rate": None,
                    "net_pnl": 0.0,
                    "avg_pnl": None,
                }
                continue

            summary[key] = {
                "count": int(len(group)),
                "win_rate": float((pnl > 0).mean() * 100) if len(group) else None,
                "net_pnl": float(pnl.sum()),
                "avg_pnl": float(pnl.mean()) if len(pnl) else None,
            }
    return summary


def summarize_long_trend_chase_filter_audit(audit_df: pd.DataFrame) -> Dict[str, Dict[str, Optional[float]]]:
    work = prepare_trade_analysis(audit_df)
    if work.empty or "audit_block_reason" not in work.columns:
        return {}

    mapping = [
        ("blocked_by_ema", "long_trend_entry_overextended_ema"),
        ("blocked_by_bar_expansion", "long_trend_entry_overextended_bar_expansion"),
    ]
    summary: Dict[str, Dict[str, Optional[float]]] = {}
    for label, block_reason in mapping:
        group = work[work["audit_block_reason"].astype(str) == block_reason].copy()
        pnl = pd.to_numeric(group.get("net_pnl"), errors="coerce").dropna()
        if group.empty or len(pnl) == 0:
            summary[label] = {
                "count": 0,
                "net_pnl": 0.0,
                "avg_pnl": None,
                "stop_loss_share_pct": None,
                "hold_le_6h_share_pct": None,
            }
            continue

        stop_loss_share = float((group["exit_bucket"].astype(str) == "stop_loss").mean() * 100.0)
        hold_le_6h_share = float((group["hold_bucket"].astype(str) == "<=6h").mean() * 100.0)
        summary[label] = {
            "count": int(len(group)),
            "net_pnl": float(pnl.sum()),
            "avg_pnl": float(pnl.mean()),
            "stop_loss_share_pct": stop_loss_share,
            "hold_le_6h_share_pct": hold_le_6h_share,
        }

    return summary


def append_long_trend_chase_filter_audit_block(
    lines: List[str],
    summary: Dict[str, Dict[str, Optional[float]]],
) -> None:
    lines.append("Long Trend Chase Filter Audit")
    if not summary:
        lines.append("  none")
        lines.append("")
        return

    for key in ["blocked_by_ema", "blocked_by_bar_expansion"]:
        item = summary.get(key)
        if not item:
            continue
        lines.append(
            f"  {key}: n={item['count']}, hypothetical pnl={fmt_num(item.get('net_pnl'))}, "
            f"avg={fmt_num(item.get('avg_pnl'))}, stop_loss_share={fmt_num(item.get('stop_loss_share_pct'))}%, "
            f"<=6h_share={fmt_num(item.get('hold_le_6h_share_pct'))}%"
        )
    lines.append("")


def strongest_signal_bucket(summary: Dict[str, Dict[str, Optional[float]]]) -> Optional[str]:
    populated = [(key, item) for key, item in summary.items() if item.get("count", 0) > 0]
    if not populated:
        return None
    best_key, _ = max(
        populated,
        key=lambda pair: (
            -999999 if pair[1].get("avg_pnl") is None else pair[1]["avg_pnl"],
            pair[1].get("count", 0),
        ),
    )
    return best_key


def build_backtest_conclusion(
    score_summary: Dict[str, Dict[str, Optional[float]]],
    side_summary: Dict[str, Dict[str, Optional[float]]],
    state_summary: Dict[str, Dict[str, Optional[float]]],
    exit_summary: Dict[str, Dict[str, Optional[float]]],
) -> List[str]:
    lines: List[str] = ["Conclusion"]

    candidates: List[Tuple[str, float]] = []
    for label, summary in [
        ("score", score_summary),
        ("side", side_summary),
        ("state", state_summary),
        ("exit", exit_summary),
    ]:
        for key, item in summary.items():
            if item.get("count", 0) > 0:
                candidates.append((f"{label}:{key}", float(item.get("net_pnl", 0.0))))

    if candidates:
        worst_label, worst_pnl = min(candidates, key=lambda x: x[1])
        lines.append(f"- Worst bucket now: {worst_label} ({fmt_num(worst_pnl)})")

    long_avg = side_summary.get("LONG", {}).get("avg_pnl")
    short_avg = side_summary.get("SHORT", {}).get("avg_pnl")
    if long_avg is not None and short_avg is not None:
        if float(long_avg) < float(short_avg):
            lines.append("- LONG is weaker than SHORT in current backtest.")
        elif float(short_avg) < float(long_avg):
            lines.append("- SHORT is weaker than LONG in current backtest.")

    trend_avg = state_summary.get("trend", {}).get("avg_pnl")
    mixed_avg = state_summary.get("mixed", {}).get("avg_pnl")
    range_avg = state_summary.get("range", {}).get("avg_pnl")
    state_candidates = [
        ("trend", trend_avg),
        ("mixed", mixed_avg),
        ("range", range_avg),
    ]
    populated_states = [(name, value) for name, value in state_candidates if value is not None]
    if populated_states:
        best_state, best_state_avg = max(populated_states, key=lambda x: x[1])
        if best_state == "trend":
            if best_state_avg is not None and float(best_state_avg) < 0:
                lines.append("- Trend is still the best state, but it is still losing money.")
            else:
                lines.append("- Trend entries are still the best of the three market states.")
        else:
            lines.append(f"- Trend is not the best state right now; {best_state} is better.")

    high_avg = score_summary.get("80+", {}).get("avg_pnl")
    comparison_candidates = []
    for bucket in ["<70", "70-79"]:
        avg_value = score_summary.get(bucket, {}).get("avg_pnl")
        if avg_value is not None:
            comparison_candidates.append((bucket, float(avg_value)))
    if high_avg is not None and comparison_candidates:
        compare_bucket, compare_avg = max(comparison_candidates, key=lambda item: item[1])
        if float(high_avg) > compare_avg:
            lines.append(f"- High-score trades are better than {compare_bucket} trades.")
        else:
            lines.append(f"- High-score trades are not clearly better than {compare_bucket} trades.")

    quality_reference = None
    if comparison_candidates:
        quality_reference = max(comparison_candidates, key=lambda item: item[1])[1]
    if long_avg is not None and short_avg is not None and high_avg is not None and quality_reference is not None:
        direction_gap = abs(float(long_avg) - float(short_avg))
        quality_gap = abs(float(high_avg) - float(quality_reference))
        if direction_gap > quality_gap:
            lines.append("- Current weakness looks more like a direction problem.")
        else:
            lines.append("- Current weakness looks more like an entry-quality problem.")

    return lines


def weekly_report_extras(pred_df: pd.DataFrame, trades_df: pd.DataFrame) -> Dict[str, Any]:
    extras: Dict[str, Any] = {
        "state_entry_summary": summarize_trade_group(trades_df, "market_state_at_entry"),
        "side_summary": summarize_trade_group(trades_df, "side"),
        "last7_allow_trade_yes": 0,
        "last7_direction_distribution": {},
        "last7_top_gate_reasons": {},
    }

    if pred_df.empty or "time" not in pred_df.columns:
        return extras

    last7 = pred_df.copy()
    last7["time"] = pd.to_datetime(last7["time"], utc=True, errors="coerce")
    cutoff = pd.Timestamp.now(tz="UTC") - pd.Timedelta(days=7)
    last7 = last7[last7["time"] >= cutoff]
    if last7.empty:
        return extras

    if "allow_trade" in last7.columns:
        allow_series = last7["allow_trade"].astype(str).str.strip().str.lower()
        extras["last7_allow_trade_yes"] = int(allow_series.isin(["true", "1", "yes"]).sum())

    if "direction" in last7.columns:
        extras["last7_direction_distribution"] = (
            last7["direction"].fillna("None").astype(str).replace("", "None").value_counts().to_dict()
        )

    if "gate_reasons" in last7.columns:
        filtered = last7[last7["gate_reasons"].fillna("").astype(str) != ""]
        reason_counts: Dict[str, int] = {}
        for reasons in filtered["gate_reasons"].astype(str):
            for reason in reasons.split("|"):
                reason = normalize_gate_reason(reason)
                if not reason or reason == "none":
                    continue
                reason_counts[reason] = reason_counts.get(reason, 0) + 1
        extras["last7_top_gate_reasons"] = dict(
            sorted(reason_counts.items(), key=lambda item: (-item[1], item[0]))[:5]
        )

    return extras


def write_dashboard_legacy_v1(
    df: pd.DataFrame,
    state: Dict[str, Any],
    signal: Dict[str, Any],
    gate: Dict[str, Any],
    bar_meta: Optional[Dict[str, Any]] = None,
) -> None:
    r = df.iloc[-1]
    equity, unrealized = current_equity(state, r)
    stats = compute_stats()
    if bar_meta is None:
        bar_meta = {}

    pos = state.get("open_position")
    pos_block = "无持仓"
    if pos:
        pos_block = (
            f"当前持仓: {pos['side']}\n"
            f"入场时间: {pos['entry_time']}\n"
            f"入场价: {fmt_num(pos['entry_price'])}\n"
            f"止损价: {fmt_num(pos['stop_price'])}\n"
            f"止盈价: {fmt_num(pos['take_price'])}\n"
            f"信号分数: {pos['signal_score']}\n"
        )

    risk_guard = risk_guard_status(state, pd.Timestamp(r["time"]))
    pause_block = "正常"
    if risk_guard["risk_guard_active"]:
        pause_block = f"暂停至: {risk_guard['paused_until']} | 原因: {risk_guard['pause_reason']}"

    allow_text = "YES" if gate["allow"] else "NO"
    gate_reasons = ", ".join(gate["reasons"]) if gate["reasons"] else "none"
    signal_reasons = ", ".join(signal["reasons"]) if signal["reasons"] else "none"
    long_breakdown_text = format_breakdown_text(signal.get("long_breakdown", {}))
    short_breakdown_text = format_breakdown_text(signal.get("short_breakdown", {}))
    state_reason_text = gate.get("state_reason") or r.get("state_reason") or "none"
    threshold_used_text = gate.get("threshold_used") if gate.get("threshold_used") is not None else "N/A(range_filter)"
    primary_block_reason_text = gate.get("primary_block_reason") or "none"
    risk_guard_paused_until = risk_guard["paused_until"] if risk_guard["paused_until"] else "none"
    risk_guard_pause_reason = risk_guard["pause_reason"] if risk_guard["pause_reason"] else "none"
    active_direction_pullback_score_enabled = "N/A"
    if signal.get("direction") == "LONG":
        active_direction_pullback_score_enabled = yes_no(bool(signal.get("long_pullback_score_enabled", False)))
    elif signal.get("direction") == "SHORT":
        active_direction_pullback_score_enabled = yes_no(bool(signal.get("short_pullback_score_enabled", False)))

    text = f"""
BTC OBSERVER V1.6 DASHBOARD
更新时间: {utc_now_str()}
最新K线时间: {to_iso(r.time)} UTC

价格: {r.close:.2f}
市场状态: {r.state}
市场状态理由: {state_reason_text}
当前阈值: {threshold_used_text}
主过滤原因: {primary_block_reason_text}

EMA20: {r.ema20:.2f}
EMA50: {r.ema50:.2f}
EMA200: {r.ema200:.2f}
RSI: {r.rsi:.2f}
ADX: {r.adx:.2f}
ATR%: {r.atr_pct * 100:.2f}%

----------------------
今日结论
----------------------
方向: {signal['direction']}
信号强度: {signal['score']}
是否允许交易: {allow_text}
不交易/过滤原因: {gate_reasons}
信号理由: {signal_reasons}
Long breakdown: {long_breakdown_text}
Short breakdown: {short_breakdown_text}
long_pullback_score_enabled: {yes_no(bool(signal.get('long_pullback_score_enabled', False)))}
short_pullback_score_enabled: {yes_no(bool(signal.get('short_pullback_score_enabled', False)))}
active_direction_pullback_score_enabled: {active_direction_pullback_score_enabled}
signal_bar_time: {bar_meta.get('signal_bar_time', to_iso(pd.Timestamp(r.time)))}
signal_direction_raw: {bar_meta.get('signal_direction_raw', signal.get('direction'))}
signal_score_raw: {bar_meta.get('signal_score_raw', signal.get('score'))}
executed_trade_this_bar: {bar_meta.get('executed_trade_this_bar', 'NO')}
execution_reason: {bar_meta.get('execution_reason', 'none')}
current_position_opened_this_bar: {bar_meta.get('current_position_opened_this_bar', 'NO')}
current_position_source: {bar_meta.get('current_position_source', 'none')}
long_trend_chase_filter_enabled: {yes_no(bool(gate.get('long_trend_chase_filter_enabled', False)))}
long_trend_chase_filter_triggered: {yes_no(bool(gate.get('long_trend_chase_filter_triggered', False)))}
long_trend_chase_block_reason: {gate.get('long_trend_chase_block_reason') or 'none'}
long_trend_chase_extension_atr: {fmt_num(gate.get('long_trend_chase_extension_atr'))}
long_trend_chase_extension_pct: {fmt_num((gate.get('long_trend_chase_extension_pct') or 0.0) * 100.0)}%
long_trend_chase_bar_range_atr: {fmt_num(gate.get('long_trend_chase_bar_range_atr'))}
long_trend_chase_two_bar_range_atr: {fmt_num(gate.get('long_trend_chase_two_bar_range_atr'))}

----------------------
系统状态
----------------------
余额(balance): {fmt_num(state['balance'])}
权益(equity): {fmt_num(equity)}
浮动盈亏: {fmt_num(unrealized)}
连续亏损: {risk_guard['consecutive_losses']}
停手状态: {pause_block}

----------------------
risk_guard_status
----------------------
consecutive_losses: {risk_guard['consecutive_losses']}
current_balance_drawdown_pct: {fmt_num(risk_guard['current_balance_drawdown_pct'])}%
drawdown_basis: balance vs peak_balance (excludes unrealized pnl)
paused_until: {risk_guard_paused_until}
pause_reason: {risk_guard_pause_reason}
pause_remaining_hours: {fmt_num(risk_guard['pause_remaining_hours'])}

{pos_block}
----------------------
观察重点
----------------------
1. trend 市场优先做，range 市场默认不做
2. mixed 市场只接受更强信号
3. 连亏/回撤触发暂停，避免硬做
4. 现在仍是观察系统，不自动下单

----------------------
历史统计
----------------------
总交易数: {stats['total_trades']}
胜率: {fmt_num(stats['win_rate'])}%
净收益: {fmt_num(stats['net_pnl'])}
平均每笔: {fmt_num(stats['avg_trade'])}
Profit Factor: {fmt_num(stats['profit_factor'])}
最长连续亏损: {stats['max_consec_losses']}
最大回撤: {fmt_num(stats['max_drawdown_pct'])}%
近7天交易数: {stats['last_7d_trades']}
""".strip() + "\n"

    with open(DASHBOARD_FILE, "w", encoding="utf-8") as f:
        f.write(text)


def write_dashboard(
    df: pd.DataFrame,
    state: Dict[str, Any],
    signal: Dict[str, Any],
    gate: Dict[str, Any],
    bar_meta: Optional[Dict[str, Any]] = None,
) -> None:
    r = df.iloc[-1]
    equity, unrealized = current_equity(state, r)
    stats = compute_historical_backtest_stats()
    if bar_meta is None:
        bar_meta = {}

    pos = normalize_open_position(dict(state["open_position"])) if state.get("open_position") else None
    risk_guard = risk_guard_status(state, pd.Timestamp(r["time"]))

    gate_reasons = ", ".join(gate["reasons"]) if gate["reasons"] else "none"
    signal_reasons = ", ".join(signal["reasons"]) if signal["reasons"] else "none"
    long_breakdown_text = format_breakdown_text(signal.get("long_breakdown", {}))
    short_breakdown_text = format_breakdown_text(signal.get("short_breakdown", {}))
    state_reason_text = gate.get("state_reason") or r.get("state_reason") or "none"
    threshold_used_text = gate.get("threshold_used") if gate.get("threshold_used") is not None else "N/A"
    risk_guard_paused_until = risk_guard["paused_until"] if risk_guard["paused_until"] else "none"
    risk_guard_pause_reason = risk_guard["pause_reason"] if risk_guard["pause_reason"] else "none"
    latest_management_event = state.get("last_management_event") or "none"
    management_events_this_bar = " | ".join(bar_meta.get("management_events_this_bar", [])) or "none"

    pos_lines = [
        "Current position: NONE",
        "initial_stop_price: none",
        "current_stop_price: none",
        "TP1: none",
        "TP2: none",
        "breakeven_triggered: NO",
        "partial_tp_triggered: NO",
        "trailing_triggered: NO",
        "current_stop_updates_count: 0",
        "tp_stage_reached: 0",
        f"latest_management_event: {latest_management_event}",
    ]
    if pos:
        flags = pos.get("management_flags", {})
        pos_lines = [
            f"Current position: {pos['side']}",
            f"symbol: {pos['symbol']}",
            f"timeframe: {pos['timeframe']}",
            f"strategy_type: {pos.get('strategy_type')}",
            f"entry_time: {pos['entry_time']}",
            f"entry_price: {fmt_num(pos['entry_price'])}",
            f"qty / remaining_qty: {fmt_num(pos['qty'], 4)} / {fmt_num(pos.get('remaining_qty', pos['qty']), 4)}",
            f"initial_stop_price: {fmt_num(pos['initial_stop_price'])}",
            f"current_stop_price: {fmt_num(pos['current_stop_price'])}",
            f"TP1: {fmt_num(pos['take_profit_1'])}",
            f"TP2: {fmt_num(pos['take_profit_2'])}",
            f"risk_R: {fmt_num(pos['risk_R'])}",
            f"sar_at_entry: {fmt_num(pos.get('sar_at_entry'))}",
            f"breakout_quality_score: {int(pos.get('breakout_quality_score', 0) or 0)}",
            f"continuation_quality_score: {int(pos.get('continuation_quality_score', 0) or 0)}",
            f"entry_quality_label: {pos.get('entry_quality_label')}",
            f"breakeven_triggered: {yes_no(bool(flags.get('breakeven_triggered', False)))}",
            f"partial_tp_triggered: {yes_no(bool(flags.get('partial_take_profit_triggered', False)))}",
            f"trailing_triggered: {yes_no(bool(flags.get('trailing_triggered', False)))}",
            f"current_stop_updates_count: {int(pos.get('current_stop_updates_count', 0))}",
            f"tp_stage_reached: {int(pos.get('tp_stage_reached', 0))}",
            f"latest_management_event: {latest_management_event}",
        ]

    text = "\n".join(
        [
            "BTC OBSERVER STRATEGY SKELETON V2 DASHBOARD",
            f"updated_at: {utc_now_str()}",
            f"latest_bar_time: {to_iso(r.time)} UTC",
            f"symbol: {active_symbol_spec()['symbol']}",
            f"timeframe: {active_symbol_spec()['timeframe']}",
            "",
            f"price: {fmt_num(float(r['close']))}",
            f"market_state: {r['state']}",
            f"market_state_reason: {state_reason_text}",
            f"strategy_type: {gate.get('strategy_type') or r.get('strategy_type')}",
            f"strategy_threshold: {threshold_used_text}",
            f"primary_block_reason: {gate.get('primary_block_reason') or 'none'}",
            "",
            f"EMA20: {fmt_num(float(r['ema20']))}",
            f"EMA50: {fmt_num(float(r['ema50']))}",
            f"EMA200: {fmt_num(float(r['ema200']))}",
            f"RSI: {fmt_num(float(r['rsi']))}",
            f"ADX: {fmt_num(float(r['adx']))}",
            f"ATR%: {fmt_num(float(r['atr_pct']) * 100.0)}%",
            f"SAR: {fmt_num(float(r['sar']) if not pd.isna(r['sar']) else None)}",
            f"SAR trend: {r.get('sar_trend', 'none')}",
            "",
            "----------------------",
            "strategy_decision",
            "----------------------",
            f"direction: {signal['direction']}",
            f"signal_score: {signal['score']}",
            f"long_score / short_score: {signal.get('long_score')} / {signal.get('short_score')}",
            f"allow_trade: {yes_no(bool(gate['allow']))}",
            f"gate_reasons: {gate_reasons}",
            f"signal_reasons: {signal_reasons}",
            f"reject_reason: {gate.get('reject_reason') or 'none'}",
            f"market_state_block: {yes_no(bool(gate.get('market_state_block', False)))}",
            f"mixed_stricter_filter_triggered: {yes_no(bool(gate.get('mixed_stricter_filter_triggered', False)))}",
            f"short_extra_filter_triggered: {yes_no(bool(gate.get('short_extra_filter_triggered', False)))}",
            f"sar_alignment_required: {yes_no(bool(gate.get('sar_alignment_required', False)))}",
            f"sar_trend_alignment: {signal.get('sar_trend_alignment')}",
            f"breakout_quality_score: {signal.get('selected_breakout_quality_score')}",
            f"continuation_quality_score: {signal.get('selected_continuation_quality_score')}",
            f"entry_quality_label: {signal.get('selected_entry_quality_label')}",
            f"quality_warnings: {' | '.join(signal.get('selected_quality_warnings', [])) or 'none'}",
            f"Long breakdown: {long_breakdown_text}",
            f"Short breakdown: {short_breakdown_text}",
            f"long_reasons: {' | '.join(signal.get('long_reasons', [])) or 'none'}",
            f"short_reasons: {' | '.join(signal.get('short_reasons', [])) or 'none'}",
            f"signal_bar_time: {bar_meta.get('signal_bar_time', to_iso(pd.Timestamp(r.time)))}",
            f"strategy_type_runtime: {bar_meta.get('strategy_type', gate.get('strategy_type'))}",
            f"executed_trade_this_bar: {bar_meta.get('executed_trade_this_bar', 'NO')}",
            f"execution_reason: {bar_meta.get('execution_reason', 'none')}",
            f"current_position_opened_this_bar: {bar_meta.get('current_position_opened_this_bar', 'NO')}",
            f"current_position_source: {bar_meta.get('current_position_source', 'none')}",
            f"management_events_this_bar: {management_events_this_bar}",
            "",
            "----------------------",
            "risk_guard_status",
            "----------------------",
            f"balance: {fmt_num(state['balance'])}",
            f"equity: {fmt_num(equity)}",
            f"unrealized_pnl: {fmt_num(unrealized)}",
            f"consecutive_losses: {risk_guard['consecutive_losses']}",
            f"current_balance_drawdown_pct: {fmt_num(risk_guard['current_balance_drawdown_pct'])}%",
            f"daily_realized_pnl: {fmt_num(risk_guard['daily_realized_pnl'])}",
            f"daily_loss_limit_hit: {yes_no(bool(risk_guard['daily_loss_limit_hit']))}",
            f"recent_loss_streak_hit: {yes_no(bool(risk_guard['recent_loss_streak_hit']))}",
            f"market_state_block: {yes_no(bool(risk_guard['market_state_block']))}",
            f"strategy_pause_reason: {risk_guard.get('strategy_pause_reason') or 'none'}",
            f"paused_until: {risk_guard_paused_until}",
            f"pause_reason: {risk_guard_pause_reason}",
            f"pause_remaining_hours: {fmt_num(risk_guard['pause_remaining_hours'])}",
            "",
            "----------------------",
            "position_management",
            "----------------------",
            *pos_lines,
            "",
            "----------------------",
            "framework_notes",
            "----------------------",
            "1. trend state -> trend_following",
            "2. mixed state -> trend_following_strict",
            "3. range state -> range_strategy_stub (disabled in phase 1)",
            "4. SAR is active in entry alignment and trailing protection",
            "",
            "----------------------",
            "historical_stats",
            "----------------------",
            f"total_trades: {stats['total_trades']}",
            f"win_rate: {fmt_num(stats['win_rate'])}%",
            f"net_pnl: {fmt_num(stats['net_pnl'])}",
            f"avg_trade: {fmt_num(stats['avg_trade'])}",
            f"profit_factor: {fmt_num(stats['profit_factor'])}",
            f"long_trade_count: {int(stats.get('long_trade_count', 0) or 0)}",
            f"short_trade_count: {int(stats.get('short_trade_count', 0) or 0)}",
            f"long_win_rate: {fmt_num(stats.get('long_win_rate'))}%",
            f"short_win_rate: {fmt_num(stats.get('short_win_rate'))}%",
            f"long_net_pnl: {fmt_num(stats.get('long_net_pnl'))}",
            f"short_net_pnl: {fmt_num(stats.get('short_net_pnl'))}",
            f"long_profit_factor: {fmt_num(stats.get('long_profit_factor'))}",
            f"short_profit_factor: {fmt_num(stats.get('short_profit_factor'))}",
            f"long_avg_hold_hours: {fmt_num(stats.get('long_avg_hold_hours'))}",
            f"short_avg_hold_hours: {fmt_num(stats.get('short_avg_hold_hours'))}",
            f"long_early_failure_rate: {fmt_num(stats.get('long_early_failure_rate'))}%",
            f"short_early_failure_rate: {fmt_num(stats.get('short_early_failure_rate'))}%",
            f"max_consecutive_losses: {stats['max_consec_losses']}",
            f"max_drawdown: {fmt_num(stats['max_drawdown_pct'])}%",
            f"last_7d_trades: {stats['last_7d_trades']}",
            "",
        ]
    )

    with open(DASHBOARD_FILE, "w", encoding="utf-8") as f:
        f.write(text)


def write_multi_asset_dashboard(
    scan_results: List[Dict[str, Any]],
    historical_stats: Optional[Dict[str, Any]] = None,
    historical_symbol_summary: Optional[Dict[str, Any]] = None,
    news_context_by_symbol: Optional[Dict[str, Dict[str, Any]]] = None,
    multi_asset_overlay: Optional[Dict[str, Any]] = None,
    pred_df: Optional[pd.DataFrame] = None,
    gate_records_df: Optional[pd.DataFrame] = None,
    system_stability_summary: Optional[Dict[str, Any]] = None,
) -> None:
    if not scan_results:
        with open(DASHBOARD_FILE, "w", encoding="utf-8") as f:
            f.write("BTC OBSERVER STRATEGY SKELETON V3 DASHBOARD\nno scan results\n")
        return

    historical_stats = historical_stats or compute_historical_backtest_stats()
    historical_trades_df = read_csv_safe(HISTORICAL_TRADES_LOG)
    pred_df = pred_df if pred_df is not None else read_csv_safe(PREDICTION_LOG)
    gate_records_df = gate_records_df if gate_records_df is not None else pd.DataFrame()
    historical_symbol_summary = historical_symbol_summary or summarize_symbol_performance_detail(historical_trades_df)
    news_context_by_symbol = news_context_by_symbol or {}
    factor_monitor_summary = summarize_factor_effectiveness_freshness_monitor(historical_trades_df)
    policy_snapshot = summarize_symbol_policy_snapshot()
    policy_recommendation_summary = summarize_symbol_policy_recommendation(historical_trades_df)
    system_stage_summary = summarize_system_stage_scope_guardrails()
    multi_asset_overlay = multi_asset_overlay or {}
    overlay_pool_state = dict(multi_asset_overlay.get("pool_state", {}) or {})
    overlay_profile_summary = dict(multi_asset_overlay.get("profile_summary", {}) or {})
    overlay_factor_health_summary = dict(multi_asset_overlay.get("factor_health_summary", {}) or {})
    overlay_graduation_summary = dict(multi_asset_overlay.get("graduation_summary", {}) or {})
    overlay_scheduler_plan = dict(multi_asset_overlay.get("scheduler_plan", {}) or {})
    system_stability_summary = dict(
        system_stability_summary
        or upgrade_state_store_structure(load_state_store()).get("system_stability_monitor", {})
        or {}
    )
    conversion_diagnostics = dict(
        multi_asset_overlay.get("conversion_diagnostics", {}) or
        summarize_candidate_tradable_conversion(
            overlay_pool_state,
            pred_df=pred_df,
            gate_records_df=gate_records_df,
            symbol_contexts=multi_asset_overlay.get("symbol_contexts", {}),
        )
    )
    trade_quality_focus = dict(
        multi_asset_overlay.get("trade_quality_focus", {}) or
        summarize_trade_quality_focus(historical_trades_df, gate_records_df=gate_records_df)
    )
    shadow_paper_guard_summary = dict(
        multi_asset_overlay.get("shadow_paper_guard_summary", {}) or
        summarize_shadow_paper_guard_suite(
            historical_trades_df,
            gate_records_df=gate_records_df,
        )
    )
    ranked_results = sorted(
        scan_results,
        key=lambda item: dashboard_focus_sort_key(
            item,
            policy_recommendation_summary.get("symbols", {}).get(item["symbol"], {}),
        ),
        reverse=True,
    )
    top_focus = ranked_results[0]
    top_focus_recommendation = policy_recommendation_summary.get("symbols", {}).get(top_focus["symbol"], {})
    top_focus_realtime = dict(top_focus.get("realtime_observation", {}) or {})
    top_focus_news = dict(news_context_by_symbol.get(top_focus["symbol"], {}) or {})
    top_focus_plan = dict(top_focus.get("bar_meta", {}).get("trade_plan_preview", {}) or {})
    top_focus_news_summary = news_context_summary_label(top_focus_news)
    top_focus_atr_regime = classify_atr_regime_label(top_focus["row"].get("atr_pct"))
    top_focus_atr_budget = atr_risk_budget_multiplier_for_regime(top_focus_atr_regime)
    top_focus_atr_participation_posture = atr_participation_posture_for_regime(top_focus_atr_regime)
    top_focus_atr_management_posture = atr_management_posture_for_regime(top_focus_atr_regime)

    lines = [
        "BTC OBSERVER STRATEGY SKELETON V3 DASHBOARD",
        f"updated_at: {utc_now_str()}",
        f"symbols_scanned: {', '.join(spec['symbol'] for spec in enabled_symbol_specs())}",
        f"shared_timeframe: {top_focus['symbol_spec']['timeframe']}",
        f"system_stage: {system_stage_summary.get('current_stage_label') or 'none'}",
        f"current_active_book: {system_stage_summary.get('active_tradable_book') or 'none'}",
        f"current_scope_guardrail: {system_stage_summary.get('scope_guardrail') or 'none'}",
        "",
        "scan_priority",
        f"top_focus_symbol: {top_focus['symbol']}",
        f"top_focus_direction: {top_focus['signal'].get('direction')}",
        f"top_focus_score: {top_focus['signal'].get('score')}",
        f"top_focus_allow_trade: {yes_no(bool(top_focus['gate'].get('allow', False)))}",
        f"top_focus_entry_quality_label: {top_focus['signal'].get('selected_entry_quality_label')}",
        f"top_focus_reject_reason: {top_focus['gate'].get('reject_reason') or 'none'}",
        f"top_focus_policy: {top_focus['state'].get('policy_snapshot', {}).get('summary') or top_focus['gate'].get('symbol_policy_summary') or symbol_policy_summary_text(top_focus['symbol_spec'])}",
        f"top_focus_recommended_policy: {top_focus_recommendation.get('recommended_policy') or 'none'}",
        f"top_focus_alignment_status: {top_focus_recommendation.get('alignment_status') or 'none'}",
        f"top_focus_status_hint: {symbol_policy_status_hint(top_focus['symbol'], top_focus_recommendation)}",
        f"top_focus_realtime_activity: {realtime_activity_text(top_focus_realtime)}",
        f"top_focus_realtime_price_change_3m: {fmt_num(top_focus_realtime.get('realtime_price_change_3m'))}%",
        f"top_focus_realtime_trade_count_3m: {int(top_focus_realtime.get('realtime_trade_count_3m', 0) or 0)}",
        f"top_focus_realtime_breakout_watch: {yes_no(bool(top_focus_realtime.get('realtime_breakout_watch', False)))}",
        f"top_focus_atr_regime: {top_focus_atr_regime}",
        f"top_focus_atr_risk_budget_multiplier: {fmt_num(top_focus_atr_budget)}",
        f"top_focus_atr_participation_posture: {top_focus_atr_participation_posture}",
        f"top_focus_atr_management_posture: {top_focus_atr_management_posture}",
        f"top_focus_news_context: {top_focus_news_summary}",
        f"top_focus_planned_entry: {fmt_num(top_focus_plan.get('planned_entry_price'))}",
        f"top_focus_planned_stop: {fmt_num(top_focus_plan.get('planned_stop_price'))}",
        f"top_focus_planned_tp1: {fmt_num(top_focus_plan.get('planned_tp1_price'))}",
        f"top_focus_planned_tp2: {fmt_num(top_focus_plan.get('planned_tp2_price'))}",
        f"top_focus_risk_posture: {(top_focus_plan.get('planned_position_posture') or 'none')} | atr={top_focus_atr_participation_posture}/{top_focus_atr_management_posture}",
        (
            f"top_focus_execution: posture={top_focus_plan.get('planned_execution_posture') or 'isolated_reduced_risk'} "
            f"margin_mode={top_focus_plan.get('planned_margin_mode') or 'isolated'} "
            f"leverage={fmt_num(top_focus_plan.get('planned_leverage'))}x "
            f"capital={fmt_num(top_focus_plan.get('planned_account_capital'))}"
        ),
        (
            f"top_focus_execution_size: qty={fmt_num(top_focus_plan.get('planned_qty'), 4)} "
            f"notional={fmt_num(top_focus_plan.get('planned_notional_value'))} "
            f"margin_required={fmt_num(top_focus_plan.get('planned_estimated_margin_required'))} "
            f"risk_amount={fmt_num(top_focus_plan.get('planned_risk_amount_quote'))}"
        ),
        (
            f"top_focus_execution_costs: total_cost={fmt_num(top_focus_plan.get('planned_estimated_total_cost'))} "
            f"scale_policy={top_focus_plan.get('planned_scale_policy') or 'add_position=not_allowed|reduce_position=allowed|partial_tp=enabled'}"
        ),
        f"factor_monitor_status: {factor_monitor_summary.get('status') or 'stable'}",
        f"top_factor_issue: {factor_monitor_summary.get('top_factor_issue') or 'none'}",
        "",
    ]

    append_four_pool_summary_block(lines, overlay_pool_state)
    append_candidate_tradable_conversion_block(lines, conversion_diagnostics)
    append_dynamic_scheduler_plan_block(lines, overlay_scheduler_plan)
    append_graduation_status_block(lines, overlay_graduation_summary)
    append_strategy_profile_layer_block(lines, overlay_profile_summary)
    append_layered_factor_health_block(lines, overlay_factor_health_summary)
    append_trade_quality_focus_block(lines, trade_quality_focus)
    append_shadow_paper_guard_block(lines, shadow_paper_guard_summary)
    append_system_stability_monitor_block(lines, system_stability_summary)

    for result in ranked_results:
        row = result["row"]
        signal = result["signal"]
        gate = result["gate"]
        state = result["state"]
        realtime_observation = dict(result.get("realtime_observation", {}) or {})
        news_context = dict(news_context_by_symbol.get(result["symbol"], {}) or {})
        news_context_summary = news_context_summary_label(news_context)
        trade_plan_preview = dict(result.get("bar_meta", {}).get("trade_plan_preview", {}) or {})
        recommendation_item = policy_recommendation_summary.get("symbols", {}).get(result["symbol"], {})
        pos = normalize_open_position(dict(state["open_position"])) if state.get("open_position") else None
        atr_regime_label = classify_atr_regime_label(row.get("atr_pct"))
        atr_risk_budget_multiplier = atr_risk_budget_multiplier_for_regime(atr_regime_label)
        atr_participation_posture = atr_participation_posture_for_regime(atr_regime_label)
        atr_management_posture = atr_management_posture_for_regime(atr_regime_label)
        lines.extend(
            [
                "----------------------",
                f"symbol: {result['symbol']}",
                f"latest_bar_time: {to_iso(pd.Timestamp(row['time']))} UTC",
                f"price: {fmt_num(float(row['close']))}",
                f"current_pool: {state.get('current_pool') or 'none'}",
                f"pool_enter_reason: {state.get('pool_enter_reason') or 'none'}",
                f"last_pool_reject_reason: {state.get('last_pool_reject_reason') or 'none'}",
                f"coin_class: {state.get('coin_class') or 'none'}",
                f"lifecycle_stage: {state.get('lifecycle_stage') or 'none'}",
                f"profile_status: {state.get('profile_status', {}).get('status') if isinstance(state.get('profile_status'), dict) else 'none'}",
                f"factor_health_status: {state.get('factor_health_status', {}).get('status') if isinstance(state.get('factor_health_status'), dict) else 'none'}",
                f"graduation_coin_stage: {state.get('graduation_status', {}).get('coin', {}).get('stage') if isinstance(state.get('graduation_status'), dict) else 'none'}",
                f"market_state: {row['state']}",
                f"strategy_type: {gate.get('strategy_type') or row.get('strategy_type')}",
                f"symbol_policy: {state.get('policy_snapshot', {}).get('summary') or gate.get('symbol_policy_summary') or symbol_policy_summary_text(result['symbol_spec'])}",
                f"symbol_policy_recommendation: {recommendation_item.get('recommended_policy') or 'none'}",
                f"policy_alignment_status: {recommendation_item.get('alignment_status') or 'none'}",
                f"symbol_status_hint: {symbol_policy_status_hint(result['symbol'], recommendation_item)}",
                f"direction: {signal.get('direction')}",
                f"signal_score: {signal.get('score')}",
                f"allow_trade: {yes_no(bool(gate.get('allow', False)))}",
                f"reject_reason: {gate.get('reject_reason') or 'none'}",
                f"breakout_quality_score: {signal.get('selected_breakout_quality_score')}",
                f"continuation_quality_score: {signal.get('selected_continuation_quality_score')}",
                f"entry_quality_label: {signal.get('selected_entry_quality_label')}",
                f"realtime_last_price: {fmt_num(realtime_observation.get('realtime_last_price'))}",
                f"realtime_activity: {realtime_activity_text(realtime_observation)}",
                f"realtime_price_change_3m: {fmt_num(realtime_observation.get('realtime_price_change_3m'))}%",
                f"realtime_trade_count_3m: {int(realtime_observation.get('realtime_trade_count_3m', 0) or 0)}",
                f"realtime_breakout_watch: {yes_no(bool(realtime_observation.get('realtime_breakout_watch', False)))}",
                f"atr_regime: {atr_regime_label}",
                f"atr_risk_budget_multiplier: {fmt_num(atr_risk_budget_multiplier)}",
                f"atr_participation_posture: {atr_participation_posture}",
                f"atr_management_posture: {atr_management_posture}",
                f"news_context: {news_context_summary}",
                f"planned_tradeable_flag: {yes_no(bool(trade_plan_preview.get('planned_tradeable_flag', False)))}",
                f"planned_position_posture: {trade_plan_preview.get('planned_position_posture') or 'none'}",
                f"planned_entry_price: {fmt_num(trade_plan_preview.get('planned_entry_price'))}",
                f"planned_stop_price: {fmt_num(trade_plan_preview.get('planned_stop_price'))}",
                f"planned_tp1_price: {fmt_num(trade_plan_preview.get('planned_tp1_price'))}",
                f"planned_tp2_price: {fmt_num(trade_plan_preview.get('planned_tp2_price'))}",
                f"planned_atr_regime: {trade_plan_preview.get('planned_atr_regime') or 'unknown'}",
                f"planned_risk_budget_multiplier: {fmt_num(trade_plan_preview.get('planned_risk_budget_multiplier'))}",
                f"planned_atr_participation_posture: {trade_plan_preview.get('planned_atr_participation_posture') or 'none'}",
                f"planned_atr_management_posture: {trade_plan_preview.get('planned_atr_management_posture') or 'none'}",
                f"planned_stop_distance_atr: {fmt_num(trade_plan_preview.get('planned_stop_distance_atr'))}",
                f"planned_tp1_distance_atr: {fmt_num(trade_plan_preview.get('planned_tp1_distance_atr'))}",
                f"planned_tp2_distance_atr: {fmt_num(trade_plan_preview.get('planned_tp2_distance_atr'))}",
                f"planned_current_pool: {trade_plan_preview.get('planned_current_pool') or 'none'}",
                f"planned_lifecycle_stage: {trade_plan_preview.get('planned_lifecycle_stage') or 'none'}",
                f"planned_profile_status: {trade_plan_preview.get('planned_profile_status') or 'none'}",
                f"planned_factor_health_status: {trade_plan_preview.get('planned_factor_health_status') or 'none'}",
                f"planned_graduation_stage: {trade_plan_preview.get('planned_graduation_stage') or 'none'}",
                f"planned_scheduler_rank: {trade_plan_preview.get('planned_scheduler_rank') if trade_plan_preview.get('planned_scheduler_rank') is not None else 'none'}",
                f"planned_scheduler_score: {fmt_num(trade_plan_preview.get('planned_scheduler_score'))}",
                f"planned_scheduler_selected: {yes_no(bool(trade_plan_preview.get('planned_scheduler_selected', False)))}",
                f"planned_allow_active_position_pool: {yes_no(bool(trade_plan_preview.get('planned_allow_active_position_pool', False)))}",
                f"planned_policy_context: {trade_plan_preview.get('planned_policy_context') or 'none'}",
                f"planned_caution_flags: {' | '.join(trade_plan_preview.get('planned_caution_flags', [])) or 'none'}",
                f"planned_primary_risks: {' | '.join(trade_plan_preview.get('planned_primary_risks', [])) or 'none'}",
                f"planned_competition_note: {trade_plan_preview.get('planned_competition_note') or 'none'}",
                *format_trade_plan_execution_lines(trade_plan_preview, prefix=""),
                f"quality_warnings: {' | '.join(signal.get('selected_quality_warnings', [])) or 'none'}",
                f"gate_reasons: {', '.join(gate.get('reasons', [])) or 'none'}",
                (
                    f"open_position: {pos['side']} @ {fmt_num(pos['entry_price'])} | "
                    f"stop={fmt_num(pos['current_stop_price'])} | tp1={fmt_num(pos['take_profit_1'])} | tp2={fmt_num(pos['take_profit_2'])}"
                    if pos
                    else "open_position: none"
                ),
                "",
            ]
        )

    lines.extend(
        [
            "----------------------",
            "historical_stats",
            "----------------------",
            f"total_trades: {historical_stats['total_trades']}",
            f"win_rate: {fmt_num(historical_stats['win_rate'])}%",
            f"net_pnl: {fmt_num(historical_stats['net_pnl'])}",
            f"profit_factor: {fmt_num(historical_stats['profit_factor'])}",
            f"max_drawdown: {fmt_num(historical_stats['max_drawdown_pct'])}%",
            "",
            "symbol_historical_snapshot",
        ]
    )
    for symbol in [spec["symbol"] for spec in enabled_symbol_specs()]:
        item = historical_symbol_summary.get("symbols", {}).get(symbol, {})
        lines.append(
            f"  {symbol}: trades={int(item.get('count', 0) or 0)}, "
            f"win_rate={fmt_num(item.get('win_rate'))}%, "
            f"net_pnl={fmt_num(item.get('net_pnl'))}, "
            f"profit_factor={fmt_num(item.get('profit_factor'))}"
        )
    lines.append(f"  insight: {historical_symbol_summary.get('insight') or 'none'}")
    lines.append("")
    append_symbol_policy_snapshot_block(lines, policy_snapshot)
    append_symbol_policy_recommendation_block(lines, policy_recommendation_summary)
    append_policy_alignment_review_block(lines, policy_recommendation_summary)

    with open(DASHBOARD_FILE, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def write_weekly_report() -> None:
    pred_df = read_csv_safe(PREDICTION_LOG)
    trades_df = read_csv_safe(TRADES_LOG)
    equity_df = read_csv_safe(EQUITY_LOG)
    stats = compute_stats()
    extras = weekly_report_extras(pred_df, trades_df)
    store = upgrade_state_store_structure(load_state_store())
    pool_state = dict(store.get("pool_state", {}) or {})
    analysis_trades_df = trades_df if not trades_df.empty else read_csv_safe(HISTORICAL_TRADES_LOG)
    profile_summary = summarize_strategy_profile_layer(analysis_trades_df, pred_df=pred_df)
    factor_health_summary = summarize_layered_factor_health(analysis_trades_df, pred_df=pred_df)
    graduation_summary = summarize_graduation_status(
        analysis_trades_df,
        pred_df=pred_df,
        factor_health_summary=factor_health_summary,
    )
    scheduler_plan = dict(pool_state.get("last_scheduler_plan", {}) or {})
    conversion_diagnostics = summarize_candidate_tradable_conversion(
        pool_state,
        pred_df=pred_df,
    )
    trade_quality_focus = summarize_trade_quality_focus(analysis_trades_df)
    shadow_paper_guard_summary = summarize_shadow_paper_guard_suite(analysis_trades_df)

    lines = [
        "BTC OBSERVER MULTI-ASSET WEEKLY REPORT",
        f"Updated: {utc_now_str()}",
        "",
        f"Total trades: {stats['total_trades']}",
        f"Win rate: {fmt_num(stats['win_rate'])}%",
        f"Net pnl: {fmt_num(stats['net_pnl'])}",
        f"Avg trade: {fmt_num(stats['avg_trade'])}",
        f"Avg hold hours: {fmt_num(stats['avg_hold_hours'])}",
        f"Profit factor: {fmt_num(stats['profit_factor'])}",
        f"Max consecutive losses: {stats['max_consec_losses']}",
        f"Max drawdown: {fmt_num(stats['max_drawdown_pct'])}%",
        "",
    ]

    state_entry_line = format_summary_line("By state at entry", extras["state_entry_summary"])
    if state_entry_line:
        lines.append(state_entry_line)

    side_line = format_summary_line("By side", extras["side_summary"])
    if side_line:
        lines.append(side_line)

    if not pred_df.empty and "market_state" in pred_df.columns:
        last7 = pred_df.copy()
        last7["time"] = pd.to_datetime(last7["time"], utc=True, errors="coerce")
        cutoff = pd.Timestamp.now(tz="UTC") - pd.Timedelta(days=7)
        last7 = last7[last7["time"] >= cutoff]
        if not last7.empty:
            state_counts = last7["market_state"].value_counts().to_dict()
            lines.append(f"Last 7d market states: {state_counts}")
            if "symbol" in last7.columns:
                lines.append(f"Last 7d symbols: {last7['symbol'].value_counts().to_dict()}")

    lines.append(f"Last 7d allow_trade YES: {extras['last7_allow_trade_yes']}")
    if extras["last7_direction_distribution"]:
        lines.append(f"Last 7d directions: {extras['last7_direction_distribution']}")
    if extras["last7_top_gate_reasons"]:
        lines.append(f"Last 7d top gate reasons: {extras['last7_top_gate_reasons']}")

    if not trades_df.empty and "exit_reason" in trades_df.columns:
        recent_reasons = trades_df["exit_reason"].value_counts().head(5).to_dict()
        lines.append(f"Top exit reasons: {recent_reasons}")

    if not equity_df.empty and "equity" in equity_df.columns:
        lines.append(f"Latest equity: {fmt_num(float(equity_df['equity'].iloc[-1]))}")

    lines.append("")
    append_four_pool_summary_block(lines, pool_state)
    append_candidate_tradable_conversion_block(lines, conversion_diagnostics)
    append_dynamic_scheduler_plan_block(lines, scheduler_plan)
    append_graduation_status_block(lines, graduation_summary)
    append_strategy_profile_layer_block(lines, profile_summary)
    append_layered_factor_health_block(lines, factor_health_summary)
    append_trade_quality_focus_block(lines, trade_quality_focus)
    append_shadow_paper_guard_block(lines, shadow_paper_guard_summary)

    with open(WEEKLY_REPORT_FILE, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def write_backtest_summary(
    trades_df: pd.DataFrame,
    equity_df: pd.DataFrame,
    df: pd.DataFrame,
    start_index: int,
    gate_records_df: Optional[pd.DataFrame] = None,
    chase_filter_audit_df: Optional[pd.DataFrame] = None,
    eth_long_gate_audit_df: Optional[pd.DataFrame] = None,
    experiment_mode: bool = False,
    effective_short_pullback_enabled: Optional[bool] = None,
    summary_path: str = BACKTEST_SUMMARY_FILE,
    symbol_run_contexts: Optional[List[Dict[str, Any]]] = None,
    sol_observer_only_experiment_review: Optional[Dict[str, Any]] = None,
    multi_asset_overlay: Optional[Dict[str, Any]] = None,
    system_stability_summary: Optional[Dict[str, Any]] = None,
) -> None:
    stats = compute_stats_from_data(trades_df, equity_df)
    state_summary = ensure_group_summary_keys(
        summarize_trade_group(trades_df, "market_state_at_entry"),
        ["trend", "mixed", "range"],
    )
    side_summary = ensure_group_summary_keys(
        summarize_trade_group(trades_df, "side"),
        ["LONG", "SHORT"],
    )

    if symbol_run_contexts:
        start_time = min(str(item["start_time"]) for item in symbol_run_contexts)
        end_time = max(str(item["end_time"]) for item in symbol_run_contexts)
        symbols_line = ", ".join(item["symbol"] for item in symbol_run_contexts)
        timeframe_line = ", ".join(sorted({str(item["timeframe"]) for item in symbol_run_contexts}))
        title = "BTC OBSERVER HISTORICAL BACKTEST V3 MULTI-ASSET"
    else:
        spec = active_symbol_spec()
        start_time = to_iso(pd.Timestamp(df.iloc[start_index]["time"]))
        end_time = to_iso(pd.Timestamp(df.iloc[-1]["time"]))
        symbols_line = spec["symbol"]
        timeframe_line = spec["timeframe"]
        title = "BTC OBSERVER HISTORICAL BACKTEST"
    final_balance = START_BALANCE
    final_equity = START_BALANCE
    if not equity_df.empty and "balance" in equity_df.columns:
        equity_work = equity_df.copy()
        if "time" in equity_work.columns:
            equity_work["time"] = pd.to_datetime(equity_work["time"], utc=True, errors="coerce")
            equity_work = equity_work.dropna(subset=["time"])
        if "symbol" in equity_work.columns and equity_work["symbol"].astype(str).nunique() > 1:
            equity_work["balance"] = pd.to_numeric(equity_work["balance"], errors="coerce")
            latest_balance = (
                equity_work.sort_values("time")
                .groupby("symbol", as_index=False)
                .tail(1)["balance"]
                .dropna()
            )
            if len(latest_balance) > 0:
                final_balance = float(latest_balance.sum())
        else:
            balance_series = pd.to_numeric(equity_work["balance"], errors="coerce").dropna()
            if len(balance_series) > 0:
                final_balance = float(balance_series.iloc[-1])
    if not equity_df.empty and "equity" in equity_df.columns:
        equity_work = equity_df.copy()
        if "time" in equity_work.columns:
            equity_work["time"] = pd.to_datetime(equity_work["time"], utc=True, errors="coerce")
            equity_work = equity_work.dropna(subset=["time"])
        if "symbol" in equity_work.columns and equity_work["symbol"].astype(str).nunique() > 1:
            equity_work["equity"] = pd.to_numeric(equity_work["equity"], errors="coerce")
            latest_equity = (
                equity_work.sort_values("time")
                .groupby("symbol", as_index=False)
                .tail(1)["equity"]
                .dropna()
            )
            if len(latest_equity) > 0:
                final_equity = float(latest_equity.sum())
        else:
            equity_series = pd.to_numeric(equity_work["equity"], errors="coerce").dropna()
            if len(equity_series) > 0:
                final_equity = float(equity_series.iloc[-1])

    lines = [
        title,
        f"Updated: {utc_now_str()}",
        f"Symbols: {symbols_line}",
        f"Timeframe: {timeframe_line}",
        f"Backtest range: {start_time} -> {end_time}",
        f"long_pullback_score_enabled: {'ON' if LONG_PULLBACK_SCORE_ENABLED else 'OFF'}",
        f"short_pullback_score_enabled: {'ON' if SHORT_PULLBACK_SCORE_ENABLED else 'OFF'}",
        f"Experiment mode: {yes_no(bool(experiment_mode))}",
        (
            "short_pullback_score_enabled effective: "
            f"{'ON' if bool(effective_short_pullback_enabled) else 'OFF'}"
            if effective_short_pullback_enabled is not None
            else "short_pullback_score_enabled effective: N/A"
        ),
        f"Long trend chase filter: {'ON' if ENABLE_LONG_TREND_CHASE_FILTER else 'OFF'}",
        f"Long trend chase filter ema enabled: {'ON' if LONG_TREND_CHASE_FILTER_EMA_ENABLED else 'OFF'}",
        f"Long trend chase filter bar expansion enabled: {'ON' if LONG_TREND_CHASE_FILTER_BAR_EXPANSION_ENABLED else 'OFF'}",
        f"Long trend max ema20 extension (ATR): {fmt_num(LONG_TREND_MAX_EMA20_EXTENSION_ATR)}",
        f"Long trend max ema20 extension (%): {fmt_num(LONG_TREND_MAX_EMA20_EXTENSION_PCT * 100.0)}%",
        f"Long trend max single-bar range (ATR): {fmt_num(LONG_TREND_MAX_BAR_RANGE_ATR)}",
        f"Long trend max two-bar range (ATR): {fmt_num(LONG_TREND_MAX_TWO_BAR_RANGE_ATR)}",
        f"ATR risk budget enabled: {yes_no(bool(risk_config().get('enable_atr_risk_budget', False)))}",
        f"ATR regime low threshold: {fmt_num(float(risk_config().get('atr_regime_low_pct', 0.0)) * 100.0)}%",
        f"ATR regime high threshold: {fmt_num(float(risk_config().get('atr_regime_high_pct', 0.0)) * 100.0)}%",
        f"ATR low risk budget multiplier: {fmt_num(float(risk_config().get('low_atr_risk_budget_multiplier', 1.0)))}",
        f"ATR normal risk budget multiplier: {fmt_num(float(risk_config().get('normal_atr_risk_budget_multiplier', 1.0)))}",
        f"ATR high risk budget multiplier: {fmt_num(float(risk_config().get('high_atr_risk_budget_multiplier', 1.0)))}",
        "",
        f"Total trades: {stats['total_trades']}",
        f"Win rate: {fmt_num(stats['win_rate'])}%",
        f"Net pnl: {fmt_num(stats['net_pnl'])}",
        f"Profit factor: {fmt_num(stats['profit_factor'])}",
        f"Max drawdown: {fmt_num(stats['max_drawdown_pct'])}%",
        f"Longest loss streak: {stats['max_consec_losses']}",
        f"Final balance: {fmt_num(final_balance)}",
        f"Final equity: {fmt_num(final_equity)}",
        f"long_trade_count: {int(stats.get('long_trade_count', 0) or 0)}",
        f"short_trade_count: {int(stats.get('short_trade_count', 0) or 0)}",
        f"long_win_rate: {fmt_num(stats.get('long_win_rate'))}%",
        f"short_win_rate: {fmt_num(stats.get('short_win_rate'))}%",
        f"long_net_pnl: {fmt_num(stats.get('long_net_pnl'))}",
        f"short_net_pnl: {fmt_num(stats.get('short_net_pnl'))}",
        f"long_profit_factor: {fmt_num(stats.get('long_profit_factor'))}",
        f"short_profit_factor: {fmt_num(stats.get('short_profit_factor'))}",
        f"long_avg_hold_hours: {fmt_num(stats.get('long_avg_hold_hours'))}",
        f"short_avg_hold_hours: {fmt_num(stats.get('short_avg_hold_hours'))}",
        f"long_early_failure_rate: {fmt_num(stats.get('long_early_failure_rate'))}%",
        f"short_early_failure_rate: {fmt_num(stats.get('short_early_failure_rate'))}%",
        "",
    ]

    state_line = format_summary_line("By state at entry", state_summary)
    if state_line:
        lines.append(state_line)

    side_line = format_summary_line("By side", side_summary)
    if side_line:
        lines.append(side_line)

    score_bucket_summary = summarize_performance_buckets(
        trades_df,
        "score_bucket",
        bucket_order=["<70", "70-79", "80+"],
    )
    symbol_performance_summary = summarize_symbol_performance_detail(trades_df)
    symbol_side_diagnostics_summary = summarize_symbol_side_diagnostics_detail(trades_df)
    symbol_policy_snapshot_summary = summarize_symbol_policy_snapshot()
    symbol_policy_recommendation_summary = summarize_symbol_policy_recommendation(trades_df)
    score_label_alignment_focus_summary = summarize_score_label_alignment_focus(trades_df)
    direction_detail_summary = summarize_performance_buckets(
        trades_df,
        "side",
        bucket_order=["LONG", "SHORT"],
    )
    state_detail_summary = summarize_performance_buckets(
        trades_df,
        "market_state_at_entry",
        bucket_order=["trend", "mixed", "range"],
    )
    exit_reason_summary = summarize_performance_buckets(
        trades_df,
        "exit_bucket",
        bucket_order=["stop_loss", "take_profit", "reverse", "time_exit", "other"],
        include_share=True,
    )
    hold_bucket_summary = summarize_performance_buckets(
        trades_df,
        "hold_bucket",
        bucket_order=["<=6h", "7-12h", "13-24h", "24h+"],
    )
    direction_market_state_summary = summarize_cross_performance(
        trades_df,
        "side",
        "market_state_at_entry",
        primary_order=["LONG", "SHORT"],
        secondary_order=["trend", "mixed", "range"],
    )
    direction_exit_summary = summarize_cross_performance(
        trades_df,
        "side",
        "exit_bucket",
        primary_order=["LONG", "SHORT"],
        secondary_order=["stop_loss", "take_profit", "reverse", "time_exit", "other"],
    )
    direction_hold_summary = summarize_cross_performance(
        trades_df,
        "side",
        "hold_bucket",
        primary_order=["LONG", "SHORT"],
        secondary_order=["<=6h", "7-12h", "13-24h", "24h+"],
    )
    symbol_side_summary = summarize_cross_performance(
        trades_df,
        "symbol",
        "side",
        primary_order=[spec["symbol"] for spec in enabled_symbol_specs()],
        secondary_order=["LONG", "SHORT"],
    )
    early_failure_audit_summary = summarize_early_failure_audit(trades_df)
    short_early_failure_breakdown_summary = summarize_short_early_failure_breakdown(
        trades_df,
        df,
    )
    trend_short_early_failure_focus_summary = summarize_trend_short_early_failure_focus(
        trades_df,
        gate_records_df if gate_records_df is not None else pd.DataFrame(),
    )
    long_trend_chase_focus_summary = summarize_long_trend_chase_focus(
        trades_df,
        gate_records_df if gate_records_df is not None else pd.DataFrame(),
    )
    long_trend_mid_continuation_focus_summary = summarize_long_trend_mid_continuation_focus(
        trades_df,
        gate_records_df if gate_records_df is not None else pd.DataFrame(),
    )
    btc_long_concentration_focus_summary = summarize_btc_long_concentration_focus(
        trades_df,
        gate_records_df if gate_records_df is not None else pd.DataFrame(),
    )
    mixed_state_focus_summary = summarize_mixed_state_focus(
        trades_df,
        gate_records_df if gate_records_df is not None else pd.DataFrame(),
    )
    eth_long_quality_focus_summary = summarize_eth_long_quality_focus(
        trades_df,
        gate_records_df if gate_records_df is not None else pd.DataFrame(),
    )
    eth_long_gate_impact_review_summary = summarize_eth_long_gate_impact_review(
        gate_records_df if gate_records_df is not None else pd.DataFrame(),
        eth_long_gate_audit_df if eth_long_gate_audit_df is not None else pd.DataFrame(),
    )
    atr_regime_review_summary = summarize_atr_regime_review(trades_df)
    atr_early_failure_review_summary = summarize_atr_early_failure_review(trades_df)
    atr_risk_leadership_review_summary = summarize_atr_risk_leadership_review(trades_df)
    active_book_distribution_summary = summarize_active_book_distribution_review(trades_df)
    active_book_stability_takeaway_summary = summarize_active_book_stability_takeaway(
        active_book_distribution_summary,
    )
    system_stage_scope_guardrails_summary = summarize_system_stage_scope_guardrails()
    factor_monitor_summary = summarize_factor_effectiveness_freshness_monitor(
        trades_df,
        gate_records_df if gate_records_df is not None else pd.DataFrame(),
        eth_long_gate_audit_df if eth_long_gate_audit_df is not None else pd.DataFrame(),
    )
    multi_asset_overlay = multi_asset_overlay or {}
    pool_state = dict(multi_asset_overlay.get("pool_state", {}) or {})
    scheduler_plan = dict(multi_asset_overlay.get("scheduler_plan", {}) or {})
    system_stability_summary = dict(
        system_stability_summary
        or upgrade_state_store_structure(load_state_store()).get("system_stability_monitor", {})
        or {}
    )
    conversion_diagnostics = dict(
        multi_asset_overlay.get("conversion_diagnostics", {}) or
        summarize_candidate_tradable_conversion(
            pool_state,
            pred_df=read_csv_safe(PREDICTION_LOG),
            gate_records_df=gate_records_df if gate_records_df is not None else pd.DataFrame(),
            symbol_contexts=multi_asset_overlay.get("symbol_contexts", {}),
        )
    )
    profile_layer_summary = dict(multi_asset_overlay.get("profile_summary", {}) or summarize_strategy_profile_layer(trades_df))
    factor_health_layer_summary = dict(
        multi_asset_overlay.get("factor_health_summary", {}) or
        summarize_layered_factor_health(
            trades_df,
            gate_records_df=gate_records_df if gate_records_df is not None else pd.DataFrame(),
            eth_long_gate_audit_df=eth_long_gate_audit_df if eth_long_gate_audit_df is not None else pd.DataFrame(),
        )
    )
    graduation_layer_summary = dict(
        multi_asset_overlay.get("graduation_summary", {}) or
        summarize_graduation_status(
            trades_df,
            factor_health_summary=factor_health_layer_summary,
        )
    )
    side_diagnostics_summary = summarize_side_diagnostics(trades_df)
    reject_reason_summary = summarize_reject_reasons(
        gate_records_df if gate_records_df is not None else pd.DataFrame()
    )
    trade_quality_focus = dict(
        multi_asset_overlay.get("trade_quality_focus", {}) or
        summarize_trade_quality_focus(
            trades_df,
            gate_records_df=gate_records_df if gate_records_df is not None else pd.DataFrame(),
        )
    )
    shadow_paper_guard_summary = dict(
        multi_asset_overlay.get("shadow_paper_guard_summary", {}) or
        summarize_shadow_paper_guard_suite(
            trades_df,
            gate_records_df=gate_records_df if gate_records_df is not None else pd.DataFrame(),
            eth_long_gate_audit_df=eth_long_gate_audit_df if eth_long_gate_audit_df is not None else pd.DataFrame(),
        )
    )
    entry_quality_label_summary = summarize_entry_quality_label_stats(trades_df)
    direction_signal_breakdown_summary = summarize_direction_signal_breakdown_detail(
        trades_df,
        df,
    )
    long_pullback_audit_summary = summarize_long_pullback_audit(
        trades_df,
        df,
    )
    chase_filter_audit_summary = summarize_long_trend_chase_filter_audit(
        chase_filter_audit_df if chase_filter_audit_df is not None else pd.DataFrame()
    )

    lines.append("")
    append_symbol_performance_detail_block(lines, symbol_performance_summary)
    append_symbol_policy_snapshot_block(lines, symbol_policy_snapshot_summary)
    append_symbol_policy_recommendation_block(lines, symbol_policy_recommendation_summary)
    append_policy_alignment_review_block(lines, symbol_policy_recommendation_summary)
    append_system_stage_scope_guardrails_block(lines, system_stage_scope_guardrails_summary)
    append_four_pool_summary_block(lines, pool_state)
    append_candidate_tradable_conversion_block(lines, conversion_diagnostics)
    append_dynamic_scheduler_plan_block(lines, scheduler_plan)
    append_graduation_status_block(lines, graduation_layer_summary)
    append_strategy_profile_layer_block(lines, profile_layer_summary)
    append_layered_factor_health_block(lines, factor_health_layer_summary)
    append_trade_quality_focus_block(lines, trade_quality_focus)
    append_shadow_paper_guard_block(lines, shadow_paper_guard_summary)
    append_system_stability_monitor_block(lines, system_stability_summary)
    append_sol_observer_only_experiment_review_block(lines, sol_observer_only_experiment_review or {})
    append_symbol_side_diagnostics_detail_block(lines, symbol_side_diagnostics_summary)
    append_performance_block(lines, "Signal Score Buckets", score_bucket_summary)
    append_performance_block(lines, "Symbol x Side Detail", symbol_side_summary)
    append_performance_block(lines, "Direction Detail", direction_detail_summary)
    append_performance_block(lines, "Market State Detail", state_detail_summary)
    append_performance_block(lines, "Exit Reason Detail", exit_reason_summary, include_share=True)
    append_performance_block(lines, "Hold Duration Detail", hold_bucket_summary)
    append_performance_block(lines, "Direction x Market State Detail", direction_market_state_summary)
    append_performance_block(lines, "Direction x Exit Reason Detail", direction_exit_summary)
    append_performance_block(lines, "Direction x Hold Hours Detail", direction_hold_summary)
    append_entry_quality_label_block(lines, entry_quality_label_summary)
    append_score_label_alignment_focus_block(lines, score_label_alignment_focus_summary)
    append_side_diagnostics_block(lines, side_diagnostics_summary)
    append_early_failure_audit_block(lines, early_failure_audit_summary)
    append_short_early_failure_breakdown_block(lines, short_early_failure_breakdown_summary)
    append_trend_short_early_failure_focus_block(lines, trend_short_early_failure_focus_summary)
    append_long_trend_chase_focus_block(lines, long_trend_chase_focus_summary)
    append_long_trend_mid_continuation_focus_block(lines, long_trend_mid_continuation_focus_summary)
    append_btc_long_concentration_focus_block(lines, btc_long_concentration_focus_summary)
    append_eth_long_quality_focus_block(lines, eth_long_quality_focus_summary)
    append_eth_long_gate_impact_review_block(lines, eth_long_gate_impact_review_summary)
    append_atr_regime_review_block(lines, atr_regime_review_summary)
    append_atr_early_failure_review_block(lines, atr_early_failure_review_summary)
    append_atr_risk_leadership_review_block(lines, atr_risk_leadership_review_summary)
    append_active_book_distribution_review_block(lines, active_book_distribution_summary)
    append_active_book_stability_takeaway_block(lines, active_book_stability_takeaway_summary)
    append_factor_effectiveness_freshness_monitor_block(lines, factor_monitor_summary)
    append_mixed_state_focus_block(lines, mixed_state_focus_summary)
    append_reject_reason_block(lines, reject_reason_summary)
    append_direction_signal_breakdown_block(lines, direction_signal_breakdown_summary)
    append_long_pullback_audit_block(lines, long_pullback_audit_summary)
    append_long_trend_chase_filter_audit_block(lines, chase_filter_audit_summary)

    lines.extend(
        build_backtest_conclusion(
            score_bucket_summary,
            direction_detail_summary,
            state_detail_summary,
            exit_reason_summary,
        )
    )

    with open(summary_path, "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")


def compact_symbol_state_for_research(symbol: str, state: Dict[str, Any]) -> Dict[str, Any]:
    state = upgrade_symbol_state_structure(state, spec=symbol_spec_for_symbol(symbol))
    return {
        "symbol": symbol,
        "enabled": bool(state.get("enabled", True)),
        "scan_rank": int(state.get("scan_rank", 999) or 999),
        "current_pool": state.get("current_pool"),
        "pool_enter_reason": state.get("pool_enter_reason"),
        "last_pool_reject_reason": state.get("last_pool_reject_reason"),
        "coin_class": state.get("coin_class"),
        "lifecycle_stage": state.get("lifecycle_stage"),
        "policy_snapshot": state.get("policy_snapshot", {}),
        "profile_status": {
            "status": state.get("profile_status", {}).get("status"),
            "summary": state.get("profile_status", {}).get("summary"),
            "sample_count": state.get("profile_status", {}).get("sample_count"),
        },
        "factor_health_status": {
            "status": state.get("factor_health_status", {}).get("status"),
            "summary": state.get("factor_health_status", {}).get("summary"),
            "top_issue": state.get("factor_health_status", {}).get("top_issue"),
        },
        "graduation_status": state.get("graduation_status", {}),
        "risk_layer_status": state.get("risk_layer_status", {}),
        "has_open_position": bool(state.get("open_position")),
        "latest_trade_plan_preview": state.get("latest_trade_plan_preview", {}),
    }


def text_file_excerpt(path: str, max_lines: int = 30) -> List[str]:
    if not os.path.exists(path):
        return []
    try:
        with open(path, "r", encoding="utf-8") as f:
            return [line.rstrip("\n") for line in f.readlines()[:max_lines]]
    except Exception:
        return []


def trim_research_snapshot_history() -> None:
    if not os.path.isdir(RESEARCH_INPUT_DIR):
        return
    files = sorted(
        [
            os.path.join(RESEARCH_INPUT_DIR, name)
            for name in os.listdir(RESEARCH_INPUT_DIR)
            if name.startswith("research_snapshot_") and name.endswith(".json")
        ],
        key=lambda path: os.path.getmtime(path),
    )
    while len(files) > RESEARCH_SNAPSHOT_HISTORY_LIMIT:
        stale = files.pop(0)
        try:
            os.remove(stale)
        except OSError:
            break


def export_research_snapshot(
    mode: str,
    multi_asset_overlay: Optional[Dict[str, Any]] = None,
    run_stats: Optional[Dict[str, Any]] = None,
    news_context_by_symbol: Optional[Dict[str, Dict[str, Any]]] = None,
    state_store_override: Optional[Dict[str, Any]] = None,
) -> str:
    multi_asset_overlay = multi_asset_overlay or {}
    news_context_by_symbol = news_context_by_symbol or {}
    store = upgrade_state_store_structure(state_store_override or load_state_store())
    ensure_dir(RESEARCH_INPUT_DIR)
    ensure_dir(RESEARCH_REPORT_DIR)
    ensure_dir(RESEARCH_PROPOSAL_DIR)
    ensure_dir(RESEARCH_PATCH_DIR)

    prediction_df = read_csv_safe(PREDICTION_LOG)
    trades_df = read_csv_safe(TRADES_LOG if mode == OBSERVER_MODE else HISTORICAL_TRADES_LOG)
    analysis_trades_df = trades_df if not trades_df.empty else read_csv_safe(HISTORICAL_TRADES_LOG)
    profile_summary = multi_asset_overlay.get("profile_summary") or summarize_strategy_profile_layer(analysis_trades_df, pred_df=prediction_df)
    factor_health_summary = multi_asset_overlay.get("factor_health_summary") or summarize_layered_factor_health(
        analysis_trades_df,
        pred_df=prediction_df,
    )
    graduation_summary = multi_asset_overlay.get("graduation_summary") or summarize_graduation_status(
        analysis_trades_df,
        pred_df=prediction_df,
        factor_health_summary=factor_health_summary,
    )
    key_logs_summary = {
        "prediction_log_rows": int(len(prediction_df)),
        "trade_log_rows": int(len(trades_df)),
        "latest_prediction_time": (
            str(prediction_df["time"].iloc[-1]) if not prediction_df.empty and "time" in prediction_df.columns else None
        ),
        "latest_trade_symbol": (
            str(trades_df["symbol"].iloc[-1]) if not trades_df.empty and "symbol" in trades_df.columns else None
        ),
    }

    snapshot = {
        "exported_at": utc_now_str(),
        "mode": mode,
        "module_inventory": store.get("module_inventory", MODULE_CLASSIFICATION),
        "research_guardrails": store.get("research_guardrails", default_research_guardrail_state()),
        "pool_summary": multi_asset_overlay.get("pool_state", store.get("pool_state", {})),
        "scheduler_plan": multi_asset_overlay.get("scheduler_plan", store.get("pool_state", {}).get("last_scheduler_plan", {})),
        "profile_summary": profile_summary,
        "factor_health_summary": factor_health_summary,
        "graduation_summary": graduation_summary,
        "symbol_states": {
            symbol: compact_symbol_state_for_research(symbol, state)
            for symbol, state in store.get("symbol_states", {}).items()
        },
        "news_context_by_symbol": news_context_by_symbol,
        "run_stats": run_stats or {},
        "key_logs_summary": key_logs_summary,
        "diagnostics_excerpt": {
            "dashboard_top": text_file_excerpt(DASHBOARD_FILE, max_lines=24),
            "weekly_report_top": text_file_excerpt(WEEKLY_REPORT_FILE, max_lines=24),
            "backtest_summary_top": text_file_excerpt(BACKTEST_SUMMARY_FILE, max_lines=24),
        },
        "main_system_guardrail": (
            "RD-Agent may consume this snapshot inside research_system only. "
            "Research outputs must remain proposal/report/patch-suggestion artifacts until manually reviewed."
        ),
        "output_paths": {
            "dashboard": DASHBOARD_FILE,
            "weekly_report": WEEKLY_REPORT_FILE,
            "backtest_summary": BACKTEST_SUMMARY_FILE,
            "observer_state": STATE_FILE,
            "research_snapshot_latest": RESEARCH_SNAPSHOT_FILE,
        },
    }

    with open(RESEARCH_SNAPSHOT_FILE, "w", encoding="utf-8") as f:
        json.dump(snapshot, f, ensure_ascii=False, indent=2)

    timestamp = datetime.now(timezone.utc).strftime("%Y%m%d_%H%M%S")
    archive_path = os.path.join(RESEARCH_INPUT_DIR, f"research_snapshot_{timestamp}.json")
    with open(archive_path, "w", encoding="utf-8") as f:
        json.dump(snapshot, f, ensure_ascii=False, indent=2)
    trim_research_snapshot_history()
    return RESEARCH_SNAPSHOT_FILE

# ------------------------
# Logging
# ------------------------


def log_prediction(
    row: pd.Series,
    state: Dict[str, Any],
    signal: Dict[str, Any],
    gate: Dict[str, Any],
    open_position_before_signal: Optional[bool] = None,
    open_position_after_signal: Optional[bool] = None,
    bar_meta: Optional[Dict[str, Any]] = None,
) -> None:
    pred_df = read_csv_safe(PREDICTION_LOG)
    if not pred_df.empty and "current_drawdown_pct" in pred_df.columns and "current_balance_drawdown_pct" not in pred_df.columns:
        pred_df = pred_df.rename(columns={"current_drawdown_pct": "current_balance_drawdown_pct"})
        pred_df.to_csv(PREDICTION_LOG, index=False)
    if bar_meta is None:
        bar_meta = {}
    realtime_observation = dict(bar_meta.get("realtime_observation", {}) or {})
    trade_plan_preview = dict(bar_meta.get("trade_plan_preview", {}) or {})

    state_filter_applied = any(
        str(reason).startswith("mixed_")
        or reason in {
            "market_state_strategy_disabled",
            "score_below_trend_strategy_threshold",
            "score_below_mixed_strategy_threshold",
        }
        for reason in gate["reasons"]
    )
    risk_guard = risk_guard_status(state, pd.Timestamp(row["time"]))
    pos = normalize_open_position(dict(state["open_position"])) if state.get("open_position") else None
    record = {
        "time": to_iso(pd.Timestamp(row["time"])),
        "price": float(row["close"]),
        "symbol": active_symbol_spec()["symbol"],
        "timeframe": active_symbol_spec()["timeframe"],
        "market_state": row["state"],
        "state_reason": gate.get("state_reason") or row.get("state_reason"),
        "threshold_used": gate.get("threshold_used"),
        "strategy_type": gate.get("strategy_type") or row.get("strategy_type"),
        "strategy_description": gate.get("strategy_description"),
        "symbol_policy_summary": gate.get("symbol_policy_summary"),
        "symbol_policy_blocked": bool(gate.get("symbol_policy_blocked", False)),
        "primary_block_reason": gate.get("primary_block_reason"),
        "reject_reason": gate.get("reject_reason"),
        "reject_reasons": "|".join(gate.get("reject_reasons", [])),
        "direction": signal["direction"],
        "signal_score": int(signal["score"]),
        "signal_score_bucket": signal_score_bucket_label(signal.get("score"), extended=True),
        "long_score": int(signal["long_score"]),
        "short_score": int(signal["short_score"]),
        "long_reasons": "|".join(signal.get("long_reasons", [])),
        "short_reasons": "|".join(signal.get("short_reasons", [])),
        "long_pullback_score_enabled": bool(signal.get("long_pullback_score_enabled", False)),
        "short_pullback_score_enabled": bool(signal.get("short_pullback_score_enabled", False)),
        "active_direction_pullback_score_enabled": (
            bool(signal.get("long_pullback_score_enabled", False))
            if signal["direction"] == "LONG"
            else (
                bool(signal.get("short_pullback_score_enabled", False))
                if signal["direction"] == "SHORT"
                else np.nan
            )
        ),
        "long_breakdown": json.dumps(signal.get("long_breakdown", {}), ensure_ascii=False, separators=(",", ":")),
        "short_breakdown": json.dumps(signal.get("short_breakdown", {}), ensure_ascii=False, separators=(",", ":")),
        "ema20": float(row["ema20"]) if not pd.isna(row["ema20"]) else np.nan,
        "ema50": float(row["ema50"]) if not pd.isna(row["ema50"]) else np.nan,
        "ema200": float(row["ema200"]) if not pd.isna(row["ema200"]) else np.nan,
        "rsi": float(row["rsi"]) if not pd.isna(row["rsi"]) else np.nan,
        "adx": float(row["adx"]) if not pd.isna(row["adx"]) else np.nan,
        "atr": float(row["atr"]) if not pd.isna(row["atr"]) else np.nan,
        "sar": float(row["sar"]) if not pd.isna(row["sar"]) else np.nan,
        "sar_trend": row.get("sar_trend"),
        "sar_alignment_required": bool(gate.get("sar_alignment_required", False)),
        "sar_trend_alignment": gate.get("sar_trend_alignment"),
        "breakout_quality_score": int(signal.get("selected_breakout_quality_score", 0) or 0),
        "continuation_quality_score": int(signal.get("selected_continuation_quality_score", 0) or 0),
        "entry_quality_label": signal.get("selected_entry_quality_label"),
        "quality_noise_flag": bool(
            signal_score_bucket_label(signal.get("score"), extended=True) == "90+"
            and str(signal.get("selected_entry_quality_label") or "unknown") != "strong"
        ),
        "quality_warnings": "|".join(signal.get("selected_quality_warnings", [])),
        "realtime_last_price": realtime_observation.get("realtime_last_price", np.nan),
        "realtime_price_change_1m": realtime_observation.get("realtime_price_change_1m", np.nan),
        "realtime_price_change_3m": realtime_observation.get("realtime_price_change_3m", np.nan),
        "realtime_trade_count_1m": int(realtime_observation.get("realtime_trade_count_1m", 0) or 0),
        "realtime_trade_count_3m": int(realtime_observation.get("realtime_trade_count_3m", 0) or 0),
        "realtime_quote_volume_1m": realtime_observation.get("realtime_quote_volume_1m", 0.0),
        "realtime_quote_volume_3m": realtime_observation.get("realtime_quote_volume_3m", 0.0),
        "realtime_activity_label": realtime_observation.get("realtime_activity_label"),
        "realtime_breakout_watch": bool(realtime_observation.get("realtime_breakout_watch", False)),
        "planned_tradeable_flag": bool(trade_plan_preview.get("planned_tradeable_flag", False)),
        "planned_entry_price": trade_plan_preview.get("planned_entry_price", np.nan),
        "planned_stop_price": trade_plan_preview.get("planned_stop_price", np.nan),
        "planned_tp1_price": trade_plan_preview.get("planned_tp1_price", np.nan),
        "planned_tp2_price": trade_plan_preview.get("planned_tp2_price", np.nan),
        "planned_atr_regime": trade_plan_preview.get("planned_atr_regime"),
        "planned_risk_budget_multiplier": trade_plan_preview.get("planned_risk_budget_multiplier", np.nan),
        "planned_atr_participation_posture": trade_plan_preview.get("planned_atr_participation_posture"),
        "planned_atr_management_posture": trade_plan_preview.get("planned_atr_management_posture"),
        "planned_stop_distance_atr": trade_plan_preview.get("planned_stop_distance_atr", np.nan),
        "planned_tp1_distance_atr": trade_plan_preview.get("planned_tp1_distance_atr", np.nan),
        "planned_tp2_distance_atr": trade_plan_preview.get("planned_tp2_distance_atr", np.nan),
        "planned_policy_context": trade_plan_preview.get("planned_policy_context"),
        "planned_position_posture": trade_plan_preview.get("planned_position_posture"),
        "planned_caution_flags": "|".join(trade_plan_preview.get("planned_caution_flags", [])),
        "fragile_volatility_context": (
            "mixed_low_atr"
            if str(row.get("state") or "") == "mixed" and classify_atr_regime_label(row.get("atr_pct")) == "low"
            else "short_low_atr"
            if signal.get("direction") == "SHORT" and classify_atr_regime_label(row.get("atr_pct")) == "low"
            else "none"
        ),
        "atr_pct": float(row["atr_pct"]) if not pd.isna(row["atr_pct"]) else np.nan,
        "trend_threshold_used": int(TREND_THRESHOLD),
        "mixed_threshold_used": int(MIXED_THRESHOLD),
        "state_filter_applied": bool(state_filter_applied),
        "open_position_before_signal": (
            bool(open_position_before_signal) if open_position_before_signal is not None else bool(state.get("open_position") is not None)
        ),
        "open_position_after_signal": (
            bool(open_position_after_signal) if open_position_after_signal is not None else bool(state.get("open_position") is not None)
        ),
        "signal_generated": bool(bar_meta.get("signal_generated", signal["direction"] is not None)),
        "trade_executed": bool(bar_meta.get("trade_executed", False)),
        "position_before_processing": bool(
            bar_meta.get("position_before_processing", state.get("open_position") is not None)
        ),
        "position_after_processing": bool(
            bar_meta.get("position_after_processing", state.get("open_position") is not None)
        ),
        "position_opened_this_bar": bool(bar_meta.get("position_opened_this_bar", False)),
        "position_source": bar_meta.get("position_source", "none"),
        "processing_mode": bar_meta.get("processing_mode", "normal"),
        "execution_reason": bar_meta.get("execution_reason", "none"),
        "long_trend_chase_filter_enabled": bool(gate.get("long_trend_chase_filter_enabled", False)),
        "long_trend_chase_filter_triggered": bool(gate.get("long_trend_chase_filter_triggered", False)),
        "long_trend_chase_block_reason": gate.get("long_trend_chase_block_reason"),
        "long_trend_chase_extension_atr": gate.get("long_trend_chase_extension_atr"),
        "long_trend_chase_extension_pct": gate.get("long_trend_chase_extension_pct"),
        "long_trend_chase_bar_range_atr": gate.get("long_trend_chase_bar_range_atr"),
        "long_trend_chase_prev_bar_range_atr": gate.get("long_trend_chase_prev_bar_range_atr"),
        "long_trend_chase_two_bar_range_atr": gate.get("long_trend_chase_two_bar_range_atr"),
        "allow_trade": bool(gate["allow"]),
        "gate_reasons": "|".join(gate["reasons"]),
        "signal_reasons": "|".join(signal["reasons"]),
        "market_state_block": bool(gate.get("market_state_block", False)),
        "mixed_stricter_filter_triggered": bool(gate.get("mixed_stricter_filter_triggered", False)),
        "short_extra_filter_triggered": bool(gate.get("short_extra_filter_triggered", False)),
        "balance": float(state["balance"]),
        "consecutive_losses": int(risk_guard["consecutive_losses"]),
        "current_balance_drawdown_pct": float(risk_guard["current_balance_drawdown_pct"]),
        "daily_realized_pnl": float(risk_guard["daily_realized_pnl"]),
        "daily_loss_limit_hit": bool(risk_guard["daily_loss_limit_hit"]),
        "recent_loss_streak_hit": bool(risk_guard["recent_loss_streak_hit"]),
        "strategy_pause_reason": risk_guard.get("strategy_pause_reason"),
        "risk_guard_active": bool(risk_guard["risk_guard_active"]),
        "risk_guard_reason": risk_guard["risk_guard_reason"],
        "paused_until": risk_guard["paused_until"],
        "pause_reason": risk_guard["pause_reason"],
        "management_events_this_bar": " | ".join(bar_meta.get("management_events_this_bar", [])),
        "latest_management_event": bar_meta.get("latest_management_event"),
        "has_open_position": bool(pos is not None),
        "position_side": pos.get("side") if pos else None,
        "position_strategy_type": pos.get("strategy_type") if pos else None,
        "position_initial_stop_price": pos.get("initial_stop_price") if pos else np.nan,
        "position_current_stop_price": pos.get("current_stop_price") if pos else np.nan,
        "position_take_profit_1": pos.get("take_profit_1") if pos else np.nan,
        "position_take_profit_2": pos.get("take_profit_2") if pos else np.nan,
        "position_breakeven_triggered": (
            bool(pos.get("management_flags", {}).get("breakeven_triggered", False)) if pos else False
        ),
        "position_partial_tp_triggered": (
            bool(pos.get("management_flags", {}).get("partial_take_profit_triggered", False)) if pos else False
        ),
        "position_trailing_triggered": (
            bool(pos.get("management_flags", {}).get("trailing_triggered", False)) if pos else False
        ),
    }
    upsert_row(PREDICTION_LOG, record, key_col=["symbol", "time"])


def prepare_equity_history(
    equity_path: str,
    mode: str,
    state_source: str,
) -> Tuple[pd.DataFrame, bool, Optional[str]]:
    history = read_csv_safe(equity_path)
    empty_history = pd.DataFrame(columns=EQUITY_LOG_COLUMNS)

    if history.empty:
        return empty_history, True, "initial_account_start"

    if "mode" not in history.columns or "state_source" not in history.columns:
        archive_legacy_file_snapshot(equity_path, "legacy_equity_history")
        return empty_history, True, "legacy_equity_history_cleared"

    mask = (
        (history["mode"].astype(str) == str(mode)) &
        (history["state_source"].astype(str) == str(state_source))
    )
    filtered = history[mask].copy()
    foreign = history[~mask].copy()
    if not foreign.empty:
        archive_legacy_file_snapshot(equity_path, "mixed_equity_history")

    if filtered.empty:
        return empty_history, True, "different_state_source_history_cleared"

    return filtered, False, None


def equity_log_metrics_from_history(
    history: pd.DataFrame,
    time_value: str,
    balance: float,
    equity: float,
    symbol: Optional[str] = None,
) -> Dict[str, float]:
    peak_equity = float(equity)

    if not history.empty and "time" in history.columns and "equity" in history.columns:
        history = history.copy()
        if symbol is not None and "symbol" in history.columns:
            history = history[history["symbol"].astype(str) == str(symbol)].copy()
        history["time"] = history["time"].astype(str)
        history = history[history["time"] != str(time_value)]
        history["equity"] = pd.to_numeric(history["equity"], errors="coerce")
        prior_equity = history["equity"].dropna()
        if len(prior_equity) > 0:
            peak_equity = max(float(prior_equity.max()), float(equity))

    if peak_equity > 0:
        drawdown_pct = max(0.0, (peak_equity - float(equity)) / peak_equity * 100.0)
    else:
        drawdown_pct = 0.0

    return {
        "peak_equity": peak_equity,
        "drawdown_pct": drawdown_pct,
        "return_pct_from_start": (float(equity) - START_BALANCE) / START_BALANCE * 100.0,
        "realized_balance_return_pct": (float(balance) - START_BALANCE) / START_BALANCE * 100.0,
    }


def equity_log_metrics(time_value: str, balance: float, equity: float) -> Dict[str, float]:
    history = read_csv_safe(EQUITY_LOG)
    return equity_log_metrics_from_history(history, time_value=time_value, balance=balance, equity=equity)


def build_equity_record(
    row: pd.Series,
    state: Dict[str, Any],
    history: Optional[pd.DataFrame] = None,
    mode: str = OBSERVER_MODE,
    state_source: str = OBSERVER_STATE_SOURCE,
    account_reset_this_bar: bool = False,
    account_reset_reason: Optional[str] = None,
) -> Dict[str, Any]:
    spec = active_symbol_spec()
    time_value = to_iso(pd.Timestamp(row["time"]))
    balance = float(state["balance"])
    equity, unrealized = current_equity(state, row)
    if history is None:
        history = read_csv_safe(EQUITY_LOG)
    metrics = equity_log_metrics_from_history(
        history,
        time_value=time_value,
        balance=balance,
        equity=float(equity),
        symbol=str(spec["symbol"]),
    )
    return {
        "time": time_value,
        "symbol": spec["symbol"],
        "timeframe": spec["timeframe"],
        "balance": balance,
        "equity": float(equity),
        "unrealized_pnl": float(unrealized),
        "has_open_position": bool(state.get("open_position") is not None),
        "peak_equity": float(metrics["peak_equity"]),
        "drawdown_pct": float(metrics["drawdown_pct"]),
        "return_pct_from_start": float(metrics["return_pct_from_start"]),
        "realized_balance_return_pct": float(metrics["realized_balance_return_pct"]),
        "mode": mode,
        "state_source": state_source,
        "account_reset_this_bar": bool(account_reset_this_bar),
        "account_reset_reason": account_reset_reason or "",
    }


def log_equity(row: pd.Series, state: Dict[str, Any]) -> None:
    history, account_reset_this_bar, account_reset_reason = prepare_equity_history(
        EQUITY_LOG,
        mode=OBSERVER_MODE,
        state_source=OBSERVER_STATE_SOURCE,
    )
    record = build_equity_record(
        row,
        state,
        history=history,
        mode=OBSERVER_MODE,
        state_source=OBSERVER_STATE_SOURCE,
        account_reset_this_bar=account_reset_this_bar,
        account_reset_reason=account_reset_reason,
    )
    updated = upsert_record_in_df(history, record, key_col=["symbol", "time"])
    updated.to_csv(EQUITY_LOG, index=False)

# ------------------------
# Charts
# ------------------------


def chart_price(df: pd.DataFrame, output_path: str = BTC_CHART_FILE) -> None:
    spec = active_symbol_spec()
    plt.figure(figsize=(14, 6))
    plt.plot(df["time"], df["close"], label="Close")
    plt.plot(df["time"], df["ema20"], label="EMA20")
    plt.plot(df["time"], df["ema50"], label="EMA50")
    plt.plot(df["time"], df["ema200"], label="EMA200")
    if "sar" in df.columns:
        plt.scatter(df["time"], df["sar"], label="SAR", s=8, alpha=0.5)
    plt.title(f"{spec['symbol']} Price")
    plt.legend()
    plt.tight_layout()
    plt.savefig(output_path)
    plt.close()


def chart_equity(
    equity_path: str = EQUITY_LOG,
    output_path: str = EQUITY_CHART_FILE,
) -> None:
    equity_df = read_csv_safe(equity_path)
    if equity_df.empty or "equity" not in equity_df.columns:
        return
    plot_df = equity_df.copy()
    if "symbol" in plot_df.columns and plot_df["symbol"].astype(str).nunique() > 1:
        plot_df["time"] = pd.to_datetime(plot_df["time"], errors="coerce", utc=True)
        plot_df["equity"] = pd.to_numeric(plot_df["equity"], errors="coerce")
        plot_df = plot_df.dropna(subset=["time", "equity"])
        if plot_df.empty:
            return
        symbol_count_by_time = plot_df.groupby("time")["symbol"].nunique()
        expected_symbol_count = max(int(symbol_count_by_time.max() or 0), 1)
        full_coverage_times = symbol_count_by_time[symbol_count_by_time >= expected_symbol_count].index
        plot_df = plot_df[plot_df["time"].isin(full_coverage_times)].copy()
        if plot_df.empty:
            return
        plot_df = (
            plot_df.groupby("time", as_index=False)["equity"]
            .sum()
            .sort_values("time")
        )
    else:
        plot_df["time"] = pd.to_datetime(plot_df["time"], errors="coerce")
        plot_df["equity"] = pd.to_numeric(plot_df["equity"], errors="coerce")
        plot_df = plot_df.dropna(subset=["time", "equity"])
        if plot_df.empty:
            return
    plt.figure(figsize=(12, 5))
    plt.plot(plot_df["time"], plot_df["equity"].astype(float))
    plt.title("Equity Curve")
    plt.tight_layout()
    plt.savefig(output_path)
    plt.close()

# ------------------------
# Main
# ------------------------


def run_nightly_observer(
    apply_sol_observer_only_experiment: bool = False,
) -> None:
    print("Fetching data...")
    ensure_csv_schema(TRADES_LOG, TRADE_LOG_COLUMNS)
    ensure_csv_schema(EQUITY_LOG, EQUITY_LOG_COLUMNS)
    policy_snapshot = snapshot_symbol_policy_overrides()
    primary_spec: Optional[Dict[str, Any]] = None

    try:
        if apply_sol_observer_only_experiment:
            set_symbol_policy_override("SOL/USDT:USDT", {"observer_only": True})

        symbol_specs = enabled_symbol_specs()
        if not symbol_specs:
            raise RuntimeError("No enabled symbols configured.")

        print("Sampling realtime Binance observation...")
        realtime_observation_by_symbol = collect_binance_realtime_observation(symbol_specs)
        print("Fetching news context...")
        news_items = fetch_recent_news_items()
        news_context_by_symbol = summarize_news_context_for_symbols(symbol_specs, news_items)
        if DEBUG_NEWS_OUTPUT:
            write_debug_news_context_log(utc_now_str(), symbol_specs, news_context_by_symbol)
        else:
            cleanup_news_debug_output()
        scan_results: List[Dict[str, Any]] = []
        primary_spec = symbol_specs[0]
        for spec in symbol_specs:
            set_active_symbol_spec(spec)
            df = build(fetch())
            indicators = indicator_config()
            if len(df) < max(indicators["ema_macro"], indicators["atr_len"], indicators["adx_len"]) + 5:
                raise RuntimeError(f"Not enough data to compute indicators for {spec['symbol']}.")

            state = load_state()
            initial_last_processed_time = state.get("last_processed_time")
            latest_index = len(df) - 1
            latest = df.iloc[latest_index]
            pending_indexes = pending_candle_indexes(df, initial_last_processed_time)
            processing_mode = "catchup" if len(pending_indexes) > 1 else "normal"

            latest_context: Optional[Dict[str, Any]] = None
            for i in pending_indexes:
                latest_context = process_candle(
                    state,
                    df,
                    i,
                    processing_mode=processing_mode,
                    initial_last_processed_time=initial_last_processed_time,
                )

            if latest_context is None:
                signal = signal_detail(df, latest_index)
                gate = trade_gate(latest, state, signal)
                state["market_state_block"] = bool(gate.get("market_state_block", False))
                open_position_before_signal = bool(state.get("open_position") is not None)
                open_position_after_signal = open_position_before_signal
                bar_meta = build_bar_processing_meta(
                    state,
                    latest,
                    signal,
                    gate,
                    position_before_processing=bool(state.get("open_position") is not None),
                    open_position_before_signal=open_position_before_signal,
                    position_after_processing=open_position_after_signal,
                    trade_executed=False,
                    closed_trade=None,
                    processing_mode="normal",
                    initial_last_processed_time=initial_last_processed_time,
                    management_events=[],
                    already_processed=True,
                )
            else:
                latest = latest_context["row"]
                signal = latest_context["signal"]
                gate = latest_context["gate"]
                open_position_before_signal = latest_context["open_position_before_signal"]
                open_position_after_signal = latest_context["open_position_after_signal"]
                bar_meta = latest_context["bar_meta"]

            realtime_observation = dict(
                realtime_observation_by_symbol.get(spec["symbol"], realtime_default_observation(spec["symbol"]))
            )
            bar_meta = dict(bar_meta)
            bar_meta["realtime_observation"] = realtime_observation
            state["latest_trade_plan_preview"] = dict(bar_meta.get("trade_plan_preview", {}) or {})
            state["latest_trade_plan_time"] = bar_meta.get("signal_bar_time", to_iso(pd.Timestamp(latest["time"])))
            state["peak_balance"] = max(float(state["peak_balance"]), float(state["balance"]))
            log_prediction(
                latest,
                state,
                signal,
                gate,
                open_position_before_signal=open_position_before_signal,
                open_position_after_signal=open_position_after_signal,
                bar_meta=bar_meta,
            )
            log_equity(latest, state)
            if spec["symbol"] == primary_spec["symbol"]:
                chart_price(df)
            save_state(state)
            scan_results.append(
                {
                    "symbol": spec["symbol"],
                    "symbol_spec": spec,
                    "df": df,
                    "row": latest,
                    "state": state,
                    "signal": signal,
                    "gate": gate,
                    "bar_meta": bar_meta,
                    "realtime_observation": realtime_observation,
                }
            )

        chart_equity()
        historical_trades_df = read_csv_safe(HISTORICAL_TRADES_LOG)
        analysis_trades_df = historical_trades_df if not historical_trades_df.empty else read_csv_safe(TRADES_LOG)
        observer_historical_stats = compute_historical_backtest_stats()
        observer_stability_trades_df = historical_trades_df if not historical_trades_df.empty else analysis_trades_df
        observer_factor_monitor_summary = summarize_factor_effectiveness_freshness_monitor(observer_stability_trades_df)
        multi_asset_overlay = apply_multi_asset_pool_overlay(
            scan_results,
            analysis_trades_df=analysis_trades_df,
            pred_df=read_csv_safe(PREDICTION_LOG),
            news_context_by_symbol=news_context_by_symbol,
            persist_state_store=True,
        )
        system_stability_summary = evaluate_system_stability_monitor(
            observer_historical_stats,
            observer_stability_trades_df,
            observer_factor_monitor_summary,
            mode=OBSERVER_MODE,
            state_store=multi_asset_overlay.get("state_store"),
            persist=True,
        )
        write_multi_asset_dashboard(
            scan_results,
            historical_stats=observer_historical_stats,
            historical_symbol_summary=summarize_symbol_performance_detail(historical_trades_df),
            news_context_by_symbol=news_context_by_symbol,
            multi_asset_overlay=multi_asset_overlay,
            pred_df=read_csv_safe(PREDICTION_LOG),
            system_stability_summary=system_stability_summary,
        )
        write_weekly_report()
        export_research_snapshot(
            mode=OBSERVER_MODE,
            multi_asset_overlay=multi_asset_overlay,
            run_stats=observer_historical_stats,
            news_context_by_symbol=news_context_by_symbol,
            state_store_override=multi_asset_overlay.get("state_store"),
        )
    finally:
        restore_symbol_policy_overrides(policy_snapshot)
        if primary_spec is not None:
            set_active_symbol_spec(primary_spec)


def execute_historical_backtest_run() -> Dict[str, Any]:
    symbol_specs = enabled_symbol_specs()
    if not symbol_specs:
        raise RuntimeError("No enabled symbols configured.")

    all_trades_frames: List[pd.DataFrame] = []
    all_equity_frames: List[pd.DataFrame] = []
    all_gate_frames: List[pd.DataFrame] = []
    all_chase_frames: List[pd.DataFrame] = []
    all_eth_long_gate_audit_frames: List[pd.DataFrame] = []
    dashboard_scan_results: List[Dict[str, Any]] = []
    symbol_run_contexts: List[Dict[str, Any]] = []
    primary_spec = symbol_specs[0]
    primary_df: Optional[pd.DataFrame] = None
    primary_start_index = 1

    for spec in symbol_specs:
        set_active_symbol_spec(spec)
        df = build(fetch())
        indicators = indicator_config()
        if len(df) < max(indicators["ema_macro"], indicators["atr_len"], indicators["adx_len"]) + 5:
            raise RuntimeError(f"Not enough data to compute indicators for {spec['symbol']}.")

        state = default_state()
        start_index = max(1, max(indicators["ema_macro"], indicators["atr_len"], indicators["adx_len"]))
        trades: List[Dict[str, Any]] = []
        equity_records: List[Dict[str, Any]] = []
        chase_filter_audit_records: List[Dict[str, Any]] = []
        eth_long_gate_audit_records: List[Dict[str, Any]] = []
        gate_records: List[Dict[str, Any]] = []
        latest_context: Optional[Dict[str, Any]] = None

        for i in range(start_index, len(df)):
            context = process_candle(state, df, i, trades_log_path=None)
            latest_context = context
            gate_records.append(
                {
                    "time": to_iso(pd.Timestamp(context["row"]["time"])),
                    "symbol": spec["symbol"],
                    "timeframe": spec["timeframe"],
                    "market_state": context["row"]["state"],
                    "strategy_type": context["gate"].get("strategy_type"),
                    "symbol_policy_summary": context["gate"].get("symbol_policy_summary"),
                    "symbol_policy_blocked": bool(context["gate"].get("symbol_policy_blocked", False)),
                    "direction": context["signal"].get("direction"),
                    "long_score": int(context["signal"].get("long_score", 0) or 0),
                    "short_score": int(context["signal"].get("short_score", 0) or 0),
                    "signal_score": int(context["signal"].get("score", 0) or 0),
                    "trade_executed": bool(context.get("bar_meta", {}).get("trade_executed", False)),
                    "allow_trade": bool(context["gate"].get("allow", False)),
                    "selected_breakout_quality_score": int(context["gate"].get("selected_breakout_quality_score", 0) or 0),
                    "selected_continuation_quality_score": int(context["gate"].get("selected_continuation_quality_score", 0) or 0),
                    "selected_entry_quality_label": str(context["gate"].get("selected_entry_quality_label") or "unknown"),
                    "selected_warning_count": int(len(context["gate"].get("selected_quality_warnings", []))),
                    "selected_clean_trend_alignment": bool(context["gate"].get("selected_clean_trend_alignment", False)),
                    "long_follow_through_confirmed": bool(context["signal"].get("long_quality", {}).get("long_follow_through_confirmed", False)),
                    "long_mid_follow_through_active": bool(context["signal"].get("long_quality", {}).get("long_mid_follow_through_active", False)),
                    "long_mid_follow_through_decay": bool(context["signal"].get("long_quality", {}).get("long_mid_follow_through_decay", False)),
                    "reject_reason": (
                        ""
                        if bool(context.get("bar_meta", {}).get("trade_executed", False))
                        else (context["gate"].get("reject_reason") or "")
                    ),
                    "reject_reasons": (
                        ""
                        if bool(context.get("bar_meta", {}).get("trade_executed", False))
                        else "|".join(context["gate"].get("reject_reasons", []))
                    ),
                }
            )
            if context["closed_trade"] is not None:
                trades.append(context["closed_trade"])
            if should_audit_long_trend_chase_candidate(context["signal"], context["gate"]):
                audit_trade = simulate_hypothetical_signal_trade(
                    df,
                    i,
                    context["signal"],
                    audit_block_reason=str(context["gate"].get("long_trend_chase_block_reason") or ""),
                )
                if audit_trade is not None:
                    chase_filter_audit_records.append(audit_trade)
            if (
                spec["symbol"] == "ETH/USDT:USDT"
                and context["signal"].get("direction") == "LONG"
                and str(context["gate"].get("primary_block_reason") or "") == "eth_long_continuation_not_clean_enough"
            ):
                audit_trade = simulate_hypothetical_signal_trade(
                    df,
                    i,
                    context["signal"],
                    audit_block_reason="eth_long_continuation_not_clean_enough",
                )
                if audit_trade is not None:
                    eth_long_gate_audit_records.append(audit_trade)

            equity_history = pd.DataFrame(equity_records, columns=EQUITY_LOG_COLUMNS)
            equity_records.append(
                build_equity_record(
                    context["row"],
                    state,
                    history=equity_history,
                    mode=HISTORICAL_MODE,
                    state_source=HISTORICAL_STATE_SOURCE,
                    account_reset_this_bar=(len(equity_records) == 0),
                    account_reset_reason="historical_backtest_start" if len(equity_records) == 0 else "",
                )
            )

        trades_df_symbol = pd.DataFrame(trades, columns=TRADE_LOG_COLUMNS)
        equity_df_symbol = pd.DataFrame(equity_records, columns=EQUITY_LOG_COLUMNS)
        gate_records_df_symbol = pd.DataFrame(gate_records)
        chase_filter_audit_df_symbol = pd.DataFrame(chase_filter_audit_records)
        eth_long_gate_audit_df_symbol = pd.DataFrame(eth_long_gate_audit_records)
        all_trades_frames.append(trades_df_symbol)
        all_equity_frames.append(equity_df_symbol)
        all_gate_frames.append(gate_records_df_symbol)
        all_chase_frames.append(chase_filter_audit_df_symbol)
        all_eth_long_gate_audit_frames.append(eth_long_gate_audit_df_symbol)

        symbol_run_contexts.append(
            {
                "symbol": spec["symbol"],
                "timeframe": spec["timeframe"],
                "start_time": to_iso(pd.Timestamp(df.iloc[start_index]["time"])),
                "end_time": to_iso(pd.Timestamp(df.iloc[-1]["time"])),
            }
        )
        if latest_context is not None:
            dashboard_scan_results.append(
                {
                    "symbol": spec["symbol"],
                    "symbol_spec": spec,
                    "df": df,
                    "row": latest_context["row"],
                    "state": state,
                    "signal": latest_context["signal"],
                    "gate": latest_context["gate"],
                    "bar_meta": latest_context.get("bar_meta"),
                }
            )
        if spec["symbol"] == primary_spec["symbol"]:
            primary_df = df
            primary_start_index = start_index

    trades_df = (
        pd.concat(all_trades_frames, ignore_index=True, sort=False)
        if all_trades_frames else pd.DataFrame(columns=TRADE_LOG_COLUMNS)
    )
    equity_df = (
        pd.concat(all_equity_frames, ignore_index=True, sort=False)
        if all_equity_frames else pd.DataFrame(columns=EQUITY_LOG_COLUMNS)
    )
    gate_records_df = pd.concat(all_gate_frames, ignore_index=True, sort=False) if all_gate_frames else pd.DataFrame()
    chase_filter_audit_df = pd.concat(all_chase_frames, ignore_index=True, sort=False) if all_chase_frames else pd.DataFrame()
    eth_long_gate_audit_df = (
        pd.concat(all_eth_long_gate_audit_frames, ignore_index=True, sort=False)
        if all_eth_long_gate_audit_frames else pd.DataFrame()
    )
    stats = compute_stats_from_data(trades_df, equity_df)
    symbol_summary = summarize_symbol_performance_detail(trades_df)
    return {
        "trades_df": trades_df,
        "equity_df": equity_df,
        "gate_records_df": gate_records_df,
        "chase_filter_audit_df": chase_filter_audit_df,
        "eth_long_gate_audit_df": eth_long_gate_audit_df,
        "dashboard_scan_results": dashboard_scan_results,
        "symbol_run_contexts": symbol_run_contexts,
        "primary_df": primary_df if primary_df is not None else pd.DataFrame(),
        "primary_start_index": primary_start_index,
        "stats": stats,
        "symbol_summary": symbol_summary,
        "primary_spec": primary_spec,
    }


def run_historical_backtest(
    long_trend_chase_filter_ema_enabled: Optional[str] = None,
    long_trend_chase_filter_bar_expansion_enabled: Optional[str] = None,
    short_pullback_off: bool = False,
    apply_sol_observer_only_experiment: bool = False,
) -> None:
    print("Fetching data for historical backtest...")
    effective_short_pullback_enabled = (
        False if short_pullback_off else bool(HISTORICAL_DEFAULT_SHORT_PULLBACK_SCORE_ENABLED)
    )
    apply_pullback_score_overrides(
        long_enabled=("on" if HISTORICAL_DEFAULT_LONG_PULLBACK_SCORE_ENABLED else "off"),
        short_enabled=("on" if effective_short_pullback_enabled else "off"),
    )
    apply_long_trend_chase_filter_overrides(
        ema_enabled=(
            long_trend_chase_filter_ema_enabled
            if long_trend_chase_filter_ema_enabled is not None
            else ("on" if HISTORICAL_DEFAULT_LONG_TREND_CHASE_FILTER_EMA_ENABLED else "off")
        ),
        bar_expansion_enabled=(
            long_trend_chase_filter_bar_expansion_enabled
            if long_trend_chase_filter_bar_expansion_enabled is not None
            else ("on" if HISTORICAL_DEFAULT_LONG_TREND_CHASE_FILTER_BAR_EXPANSION_ENABLED else "off")
        ),
    )
    policy_snapshot = snapshot_symbol_policy_overrides()
    primary_spec: Optional[Dict[str, Any]] = None

    try:
        symbol_specs = enabled_symbol_specs()
        if not symbol_specs:
            raise RuntimeError("No enabled symbols configured.")
        primary_spec = symbol_specs[0]
        sol_spec = next((spec for spec in symbol_specs if str(spec.get("symbol")) == "SOL/USDT:USDT"), None)
        baseline_result: Optional[Dict[str, Any]] = None
        experiment_review: Optional[Dict[str, Any]] = None

        if apply_sol_observer_only_experiment:
            baseline_sol_policy = (
                current_policy_label_for_spec(sol_spec) if sol_spec is not None else "not_configured"
            )
            baseline_result = execute_historical_backtest_run()
            set_symbol_policy_override("SOL/USDT:USDT", {"observer_only": True})
            experiment_sol_policy = (
                current_policy_label_for_spec(sol_spec) if sol_spec is not None else "not_configured"
            )
            run_result = execute_historical_backtest_run()
            experiment_review = summarize_sol_observer_only_experiment_review(
                baseline_result["stats"],
                baseline_result["symbol_summary"],
                run_result["stats"],
                run_result["symbol_summary"],
                baseline_sol_policy=baseline_sol_policy,
                experiment_sol_policy=experiment_sol_policy,
            )
        else:
            run_result = execute_historical_backtest_run()

        trades_df = run_result["trades_df"]
        equity_df = run_result["equity_df"]
        gate_records_df = run_result["gate_records_df"]
        chase_filter_audit_df = run_result["chase_filter_audit_df"]
        eth_long_gate_audit_df = run_result["eth_long_gate_audit_df"]
        dashboard_scan_results = run_result["dashboard_scan_results"]
        symbol_run_contexts = run_result["symbol_run_contexts"]
        primary_df = run_result["primary_df"]
        primary_start_index = int(run_result["primary_start_index"])
        primary_spec = run_result["primary_spec"]
        set_active_symbol_spec(primary_spec)

        trades_df.to_csv(HISTORICAL_TRADES_LOG, index=False)
        equity_df.to_csv(HISTORICAL_EQUITY_LOG, index=False)
        if not primary_df.empty:
            chart_price(primary_df, output_path=HISTORICAL_BTC_CHART_FILE)
        chart_equity(
            equity_path=HISTORICAL_EQUITY_LOG,
            output_path=HISTORICAL_EQUITY_CHART_FILE,
        )
        multi_asset_overlay = apply_multi_asset_pool_overlay(
            dashboard_scan_results,
            analysis_trades_df=trades_df,
            gate_records_df=gate_records_df,
            eth_long_gate_audit_df=eth_long_gate_audit_df,
            persist_state_store=False,
        )
        factor_monitor_summary = summarize_factor_effectiveness_freshness_monitor(
            trades_df,
            gate_records_df if gate_records_df is not None else pd.DataFrame(),
            eth_long_gate_audit_df if eth_long_gate_audit_df is not None else pd.DataFrame(),
        )
        system_stability_summary = evaluate_system_stability_monitor(
            run_result["stats"],
            trades_df,
            factor_monitor_summary,
            mode=HISTORICAL_MODE,
            state_store=multi_asset_overlay.get("state_store"),
            persist=True,
        )
        write_backtest_summary(
            trades_df,
            equity_df,
            primary_df,
            start_index=primary_start_index,
            gate_records_df=gate_records_df,
            chase_filter_audit_df=chase_filter_audit_df,
            eth_long_gate_audit_df=eth_long_gate_audit_df,
            experiment_mode=bool(short_pullback_off or apply_sol_observer_only_experiment),
            effective_short_pullback_enabled=effective_short_pullback_enabled,
            symbol_run_contexts=symbol_run_contexts,
            sol_observer_only_experiment_review=experiment_review,
            multi_asset_overlay=multi_asset_overlay,
            system_stability_summary=system_stability_summary,
        )
        write_multi_asset_dashboard(
            dashboard_scan_results,
            historical_stats=run_result["stats"],
            historical_symbol_summary=run_result["symbol_summary"],
            multi_asset_overlay=multi_asset_overlay,
            pred_df=read_csv_safe(PREDICTION_LOG),
            gate_records_df=gate_records_df,
            system_stability_summary=system_stability_summary,
        )
        export_research_snapshot(
            mode=HISTORICAL_MODE,
            multi_asset_overlay=multi_asset_overlay,
            run_stats=run_result["stats"],
            state_store_override=multi_asset_overlay.get("state_store"),
        )
    finally:
        restore_symbol_policy_overrides(policy_snapshot)
        if primary_spec is not None:
            set_active_symbol_spec(primary_spec)

def mode_output_files(mode: str) -> List[str]:
    if mode == "observer":
        files = [
            DASHBOARD_FILE,
            PREDICTION_LOG,
            TRADES_LOG,
            EQUITY_LOG,
            BTC_CHART_FILE,
            EQUITY_CHART_FILE,
            WEEKLY_REPORT_FILE,
            STATE_FILE,
        ]
        if DEBUG_NEWS_OUTPUT:
            files.append(NEWS_DEBUG_LOG)
        return files
    if mode == "backtest":
        return [
            BACKTEST_SUMMARY_FILE,
            HISTORICAL_TRADES_LOG,
            HISTORICAL_EQUITY_LOG,
            HISTORICAL_BTC_CHART_FILE,
            HISTORICAL_EQUITY_CHART_FILE,
        ]
    return []


def print_run_output_summary(mode: str) -> None:
    print("")
    print(f"[Run Complete] mode={mode}")
    print("Generated / updated files:")
    for path in mode_output_files(mode):
        print(f"  - {path}")


def prompt_local_run_mode() -> str:
    menu_text = (
        "\n"
        "Select local run mode:\n"
        "  1. observer\n"
        "  2. backtest\n"
        "  3. run_both\n"
    )
    mapping = {
        "1": "observer",
        "2": "backtest",
        "3": "both",
        "observer": "observer",
        "backtest": "backtest",
        "run_both": "both",
        "both": "both",
    }

    while True:
        print(menu_text)
        choice = input("Enter 1 / 2 / 3: ").strip().lower()
        selected_mode = mapping.get(choice)
        if selected_mode is not None:
            return selected_mode
        print("Invalid selection. Please enter 1, 2, 3, observer, backtest, or run_both.")


def run_mode(mode: str, args: argparse.Namespace) -> None:
    normalized_mode = str(mode).strip().lower()

    if not DEBUG_NEWS_OUTPUT:
        cleanup_news_debug_output()

    if normalized_mode == "observer":
        run_nightly_observer(
            apply_sol_observer_only_experiment=bool(args.apply_sol_observer_only_experiment),
        )
        print_run_output_summary("observer")
        return

    if normalized_mode == "backtest":
        run_historical_backtest(
            long_trend_chase_filter_ema_enabled=args.long_trend_chase_filter_ema_enabled,
            long_trend_chase_filter_bar_expansion_enabled=args.long_trend_chase_filter_bar_expansion_enabled,
            short_pullback_off=bool(args.short_pullback_off),
            apply_sol_observer_only_experiment=bool(args.apply_sol_observer_only_experiment),
        )
        print_run_output_summary("backtest")
        return

    if normalized_mode == "both":
        print("Running mode sequence: backtest -> observer")
        run_mode("backtest", args)
        run_mode("observer", args)
        print("")
        print("[Run Complete] mode=both")
        print("Sequence finished: backtest -> observer")
        return

    raise ValueError(f"Unsupported mode: {mode}")


def should_prompt_for_mode(args: argparse.Namespace) -> bool:
    return args.mode is None


def build_cli_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="BTC observer / historical backtest")
    parser.add_argument(
        "--mode",
        choices=["observer", "backtest", "both"],
        default=None,
        help="observer = nightly paper observer, backtest = full historical simulation, both = backtest then observer",
    )
    parser.add_argument(
        "--long-trend-chase-filter-ema-enabled",
        choices=["on", "off"],
        default=None,
        help="Optional backtest override for long trend chase EMA branch.",
    )
    parser.add_argument(
        "--long-trend-chase-filter-bar-expansion-enabled",
        choices=["on", "off"],
        default=None,
        help="Optional backtest override for long trend chase bar-expansion branch.",
    )
    parser.add_argument(
        "--short-pullback-off",
        action="store_true",
        help="Optional backtest experiment: disable SHORT pullback scoring for this run only.",
    )
    parser.add_argument(
        "--apply-sol-observer-only-experiment",
        action="store_true",
        help="Optional observer/backtest experiment: force SOL to observer_only for this run only.",
    )
    return parser


def maybe_wait_for_exit(launched_from_menu: bool) -> None:
    if launched_from_menu:
        input("\nPress Enter to exit...")


def main() -> None:
    parser = build_cli_parser()
    args = parser.parse_args()
    launched_from_menu = should_prompt_for_mode(args)

    try:
        selected_mode = prompt_local_run_mode() if launched_from_menu else str(args.mode)
        run_mode(selected_mode, args)
    finally:
        maybe_wait_for_exit(launched_from_menu)


if __name__ == "__main__":
    main()







