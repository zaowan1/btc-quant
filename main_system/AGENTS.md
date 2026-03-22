\# AGENTS.md



\## Project overview

This project is a BTC quantitative observer / backtest system focused on practical trading validation, not academic research.



Current stage:

\- Single-asset quality optimization first

\- Observer + historical backtest workflow

\- 1 month paper-test style validation

\- Main goal is to check whether the system can produce relatively stable and practical trading signals



Current main script:

\- btc\_observer\_v1\_6.py



Common outputs:

\- dashboard.txt

\- prediction\_log.csv

\- backtest\_trades.csv

\- equity\_curve.csv

\- btc\_chart.png



\## Core project goal

The long-term goal is to build a practical and robust leveraged crypto trading system, first for observation and validation, then semi-automatic execution, and later full automation.



But the CURRENT priority is NOT multi-asset expansion and NOT aggressive optimization.

The CURRENT priority is improving single-asset trade quality.



\## Current development priority

Focus on these problems first:

1\. SHORT side is weaker than LONG

2\. mixed market logic is still too rough

3\. entry quality is not strong enough

4\. early failure detection is not strong enough

5\. reject reasons and diagnostics should be clearer and more useful



Do not jump to multi-asset expansion unless explicitly requested.

Do not chase parameter overfitting or “holy grail” tuning.



\## Development style rules

When modifying this project, follow these rules strictly:



\- Make small, narrow, controlled changes

\- One task at a time

\- Preserve existing main flow and output structure as much as possible

\- Prefer local function-level edits over broad refactors

\- Do not rewrite large sections unless explicitly required

\- Do not change too many parameters at once

\- If uncertain, add diagnostics first instead of forcing a logic rewrite

\- Keep the system practical, understandable, and easy to verify



\## What to optimize for

Prioritize:

\- signal quality

\- market-state suitability

\- drawdown control

\- losing streak protection

\- whether the system should trade or stay out

\- practical robustness across trend / range / mixed environments



Do not optimize only for more signals.

Do not optimize only for backtest profit if it weakens robustness.



\## Required output after each code change

After making any code change, always provide:



1\. What changed

2\. Why it changed

3\. Which functions/sections were affected

4\. Risks or possible side effects

5\. How to verify the change

6\. Whether historical backtest compatibility may be affected

7\. Whether output fields / dashboard structure changed



\## Diagnostics preference

If the requested task involves signal weakness, entry quality, or trade filtering:

\- prefer improving diagnostic visibility first

\- expose clearer reject reasons

\- expose clearer entry quality labels

\- compare LONG vs SHORT behavior when relevant

\- compare trend vs mixed behavior when relevant



\## Things to avoid

Avoid:

\- large architecture rewrites

\- changing multiple subsystems in one task

\- adding unnecessary complexity

\- hidden behavioral drift

\- silent output format changes

\- breaking existing logs or dashboard fields without explicit warning



\## Current strategy direction

Current roadmap:

\- v2.x: improve single-asset trade quality

\- then multi-asset scanning

\- then market-state-specific strategy activation

\- then semi-automatic trading

\- then full automation with remote notification/control



So for now:

\- improve quality first

\- improve diagnostics first

\- improve robustness first

\- do not prematurely optimize automation/execution layers



\## Preferred response style

When asked to implement a change:

\- keep response structured

\- be concrete and practical

\- explain tradeoffs briefly

\- do not over-explain theory

\- keep modifications reviewable and easy to test



When asked to analyze outputs:

focus especially on:

\- signal frequency

\- consecutive losses

\- max drawdown

\- whether the current market fits the strategy

\- whether the strategy is avoiding bad trades or becoming too conservative

