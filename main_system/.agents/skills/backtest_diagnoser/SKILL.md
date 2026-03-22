\---

name: backtest-diagnoser

description: Use this skill when the user wants analysis of observer or backtest outputs such as dashboard.txt, prediction\_log.csv, backtest\_trades.csv, and equity\_curve.csv, especially to evaluate signal quality, drawdown, losing streaks, and whether the strategy suits the current market.

\---



\# backtest\_diagnoser



\## Purpose

This skill analyzes the trading system outputs from observer runs and historical backtests.



Typical files:

\- dashboard.txt

\- prediction\_log.csv

\- backtest\_trades.csv

\- equity\_curve.csv



\## Core analysis checklist

Always analyze:

\- signal frequency

\- LONG vs SHORT quality

\- market-state fit

\- consecutive losses

\- max drawdown

\- practical next fix

