\---

name: quant-patch-small

description: Use this skill when the task is a narrow code change in the trading system, especially when the user wants small, controlled, verifiable edits without changing the main architecture.

\---



\# quant\_patch\_small



\## Purpose

This skill is for small, controlled modifications to the trading system.



Use this skill when:

\- the task is narrow and specific

\- the user wants minimal change

\- the existing structure should be preserved

\- the change should be easy to review and verify



Do NOT use this skill when:

\- the user explicitly requests a major redesign

\- the task is primarily analysis of logs/results without code edits

\- the user asks for large multi-module restructuring



\## Required behavior

When using this skill:



1\. Make the smallest effective change

2\. Prefer local edits over broad refactors

3\. Preserve current output structure unless explicitly requested

4\. Avoid changing multiple behaviors at once

5\. If logic confidence is low, improve diagnostics before adding aggressive rules

6\. Keep naming and style consistent with the existing project

