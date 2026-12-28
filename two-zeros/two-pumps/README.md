# Which alarm earned the repair?

**Two pumps, two warnings, one spare part.** Both pumps work today. The self-model warns that Peach will fail at the next watering. A standard monitor warns that Plum will fail. You have time to repair just one.

[**Download the experiment (ZIP)**](https://github.com/Grativy6/peer-review/raw/refs/heads/main/two-zeros/two-pumps.zip) · [Lean proof](Alarm.lean) · [Python replay](check.py)

[Try the switch](https://grativy6.github.io/peer-review/two-zeros/two-pumps/WhichAlarm.html) in your browser. For offline use, extract the ZIP and open `WhichAlarm.html`. You can also play on paper below.

## Try it before looking at the answer

An independent evaluator freezes both warnings and runs the next watering twice on isolated copies. The inputs and the deadline stay fixed. Repairing a pump guarantees it runs and leaves the other pump alone.

| Replay | Pumps that run |
| --- | ---: |
| Repair neither | 1 of 2 |
| Repair both | 2 of 2 |

Which warning should you follow? What is the smallest extra observation that would settle it?

<details>
<summary><strong>Reveal the two possible histories</strong></summary>

| Without repairs | Fix only Peach | Fix only Plum | Better warning |
| --- | ---: | ---: | --- |
| Peach fails, Plum runs | 2 run | 1 runs | Self-model |
| Peach runs, Plum fails | 1 runs | 2 run | Standard |

The two totals and the warnings are identical in both histories. Any decision based only on that record must give the same answer twice. The correct choices are opposite.

Ask **“Did Peach fail without a repair?”** Yes means follow the self-model. No means follow the standard monitor. One bit is sufficient here, and zero bits cannot distinguish these two cases.

</details>

## How much can totals hide?

Across $n$ trials, let $a$ count warnings before a fixed deadline and $f$ count failures without intervention. Each trial has one warning bit and one untreated failure bit. A hit means both bits are set. If all pairings are admissible, the possible hit counts $h$ are exactly the integers in

$$
\max(0,a+f-n)\ \le h \le\ \min(a,f).
$$

At most $n-a$ failures fit outside the warned trials. At most $a$ warnings and $f$ failures can overlap. Every integer between the bounds works. Put $h$ failures inside the warned trials and $f-h$ outside.

**The totals determine the hit count exactly when at least one column is constant.** Either the monitor warns every time or never, or every untreated trial fails or none do. For example, ten trials with five warnings and five untreated failures permit every hit count from zero to five.

## Why keep the pairing?

This example grew out of [EFMW’s Recursive Transformational Function paper, especially H6](https://github.com/enuminous/papers/blob/133621dc9fea148ae1dc6034192448cb56ded8f0/Recursive-Transformational-Function-EFMW-2026-12-27.md#L185-L199). The paper proposes testing whether changes in a system’s predictions about itself can warn of trouble before external performance drops. Its [protocol](https://github.com/enuminous/papers/blob/133621dc9fea148ae1dc6034192448cb56ded8f0/Recursive-Transformational-Function-EFMW-2026-12-27.md#L133-L181) calls for independent evaluation and matched controls.

A useful warning can prompt a repair that prevents the event it predicted. To score the warning, keep its trial ID, time, target and prediction horizon. Where safe matched copies are available, pair it with the untreated outcome for that same trial. Score the intervention separately against a declared alternative.

The puzzle checks **which pump to target** under the stated repair rule. Testing lead time needs timestamps. Estimating effects in a noisy system needs repeated trials and uncertainty estimates. This exercise supplies no empirical ranking of monitors and does not establish or refute H6.

## Replay

Run these commands from the extracted folder. The interactive page needs neither tool.

~~~sh
python3 -B check.py
lean Alarm.lean
~~~

* [check.py](check.py) uses the Python standard library, version 3.10 or newer. It checks both one-repair choices and all 1,398,101 pairs of labelled warning and failure sets for $0 \le n \le 10$.
* [Alarm.lean](Alarm.lean) uses Lean 4.33.1 with Std. `Alarm.sharp` proves the bounds and attainability for nonnegative cell counts. `Alarm.determined_iff` proves the uniqueness criterion. `Alarm.pumps` witnesses both hit counts when $n=2$ and $a=f=1$. The file prints each theorem’s axioms.
* [SHA256SUMS](SHA256SUMS) lists the four source files. On systems with `sha256sum`, run `sha256sum -c SHA256SUMS`.

*Chris Pang with Hearthline (OpenAI Codex) · 27 December 2026 · Independent worked example for review 08. The two pumps are a teaching model introduced here.*
