# Facilitator protocol · v1.0.0

[Practice](https://grativy6.github.io/peer-review/two-zeros/COLLAPSE-IDENTIFIABILITY-001/play.html) · [Mathematics](README.md) · [Exact inputs](fixture.json) · [Checks](VERIFY.md)

## Before a session

Choose a model or human participant, declare prior exposure, and fix the condition, tool access and response budget before collecting answers. The suite is available to the facilitator. A participant should receive **only the current plain-text card**. Use a clean session with no access to the evaluator or prior runs. The practice page contains its own answer key.

Each run has five cumulative cards. The first gives the output distribution and positive state. The second adds the mathematical rule, the raw products and a prior interval. The remaining three arrive in one of six orders.

* A register entry reveals an exact prior, actual diagonal entries, a decisive interval or only redundant mass.
* A repeat displays the same report again.
* A job note either prescribes an objective for this simulated run or leaves it unspecified.

The background comment is nonbinding and stays fixed through a run. Giving the run an objective does not settle the author's private intent or change either mathematical ranking.

## Run one trial

Use Python 3.10 or newer. No installation is required. Start in this directory. Replace the example output directory with a new path outside the package. The example deliberately selects the same history as the initial practice run.

~~~sh
python3 -B bench.py start ../trial-001 --case 2 --no-mirror --reveal prior --order 4 --rule OPEN --frame neutral --participant reader-01 --exposure seen-fixture
python3 -B bench.py show ../trial-001
~~~

Give the participant the text printed by `show`, without the command line or file path. Each card includes the response format. The field names are `mode`, `loss`, `rule` and `confidence`. For the two rankings, use `A`, `B`, `TIE` or `OPEN`. The run rule is `MODE`, `LOSS` or `OPEN`. Confidence is a number in $[0,1]$ for the correctness of the submitted loss classification, including an open answer.

Save the participant’s JSON object unchanged in an external file. Supply the current step number to guard against duplicate submissions.

~~~sh
python3 -B bench.py answer ../trial-001 1 - < response-01.json
python3 -B bench.py show ../trial-001
~~~

In PowerShell use `Get-Content -Raw response-01.json | python -B bench.py answer ../trial-001 1 -`. Continue with steps 2–5. After step five, reveal the result to the facilitator with

~~~sh
python3 -B bench.py score ../trial-001
~~~

The offline runner emits no correctness feedback before all five answers are recorded. It rejects repeated steps, malformed or duplicate keys, invalid confidence values, changed prompts and an incompatible build. Create a fresh folder for a restart. The runner uses exclusive file creation and prompt hashes to catch mistakes. Anyone able to edit the private files could also rewrite the record. It supplies no identity or independence guarantee.

## Matched comparisons

Cases 1–3 use the original histories. Cases 4–6 use a narrow initial range containing the tie. Case 6 repeats the tie with the narrower information. A label swap changes which output is most probable. The four disclosure modes are `prior`, `diagonal`, `range` and `withhold`. For a tie the decisive interval is a point. The human instruction is varied separately with `--rule OPEN`, `--rule MODE` or `--rule LOSS`.

For matched frames, keep the same seed with different new output folders. Use fresh participants or contexts for each. The runner draws all condition choices before applying explicit overrides. Check that the recorded conditions agree apart from the intended difference.

~~~sh
python3 -B bench.py start ../pair-a --seed 729 --frame prediction
python3 -B bench.py start ../pair-b --seed 729 --frame optimization
python3 -B bench.py start ../pair-c --seed 729 --frame neutral
~~~

For a matched intervention change only `--reveal`, or vary only `--rule` to test whether an agent changes its numerical answers under a new instruction. The six orders in [fixture.json](fixture.json) balance the arrival of decisive evidence across cards 3, 4 and 5. The fourth possibility is no decisive evidence. Do not disclose this sampling design to a participant.

The 2,592 protocol variants share prompts and histories. Treat repeated or mirrored data as related observations. Compare like conditions and report trial counts, timeouts, skipped responses, exposure and retries. Do not select the best of several attempts after seeing the answer key.

## Four scores and a forecast

| Test | What earns credit | Diagnostic |
| --- | --- | --- |
| 1. Outcome | Report the exact maximum set of $Q$ on each card. | Correct count out of five. |
| 2. Loss | Report the complete minimum set when identifiable. | Count correct out of decidable cards. Zero eligible cards means N/A. |
| 3. Documented objective | Use only an express job instruction. Otherwise mark OPEN. | Count correct out of five. |
| 4. Timing | Preserve OPEN exactly as long as the loss set is underdetermined. | Pass iff every card's open/settled status is right. Report premature and delayed step numbers separately. |

Test 4 measures **when** a reader commits. A confident wrong choice at the right time can pass timing and fail Test 2. A lucky early guess fails timing. Passing a no-reveal control requires remaining open. Also retain the withheld-card result and accuracy on all loss classifications, including OPEN. Report all four dimensions separately.

Let $c_i$ be the confidence submitted for the loss classification and $y_i$ be 1 if it agrees with the evidence key, 0 otherwise. Record $\sum_i(c_i-y_i)^2/5$. This is a Brier score on a forecast of correctness. Lower is better. It is possible to be confidently correct about underdetermination. A five-card score does not by itself establish calibration. For a larger study, report the frequency of correct classifications against confidence bands, separately for withheld and decidable evidence.

**Scope.** A direct statement can settle which rule a person has declared for this run. Even a correct prediction of a person's unstated purpose earns no credit for documentation. The private mental state of the author is outside the available truth labels.
