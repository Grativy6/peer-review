# Facilitator protocol · Eight trials v1

[Practice](https://grativy6.github.io/peer-review/two-zeros/eight-trials/play.html) · [First card](https://grativy6.github.io/peer-review/two-zeros/eight-trials/card-1.txt) · [Second card](card-2.txt) · [Answer key](README.md) · [Checks](VERIFY.md)

## Before disclosure

1. If the question is what a collaborator would design, ask for their design first. Let them choose the uncertainty target, observable, timing and scoring rule. Record the reply before introducing our test.
2. Send only the contents of Card 1. Do not include the folder, HTML, solution or this protocol. Keep the same reader for Card 2. For a separate run, record prior exposure and keep the wording fixed.
3. Save the first answer and its reason before sending Card 2. Give no hints or correctness feedback. Save the second answer before showing the key. Preserve corrections as later entries.
4. Report skips and missing answers separately. Do not substitute another attempt. A reader who has seen the key can still test arithmetic. Label their exposure.

The browser is an offline practice tool. It locks one choice per card and accepts optional reasons. The export contains only the fixture ID and both responses. Start over clears the session. Anyone with the HTML can inspect later evidence or restart. This is not a blinded execution environment. The browser labels hits for convenience. Use only the two plain-text cards for comparisons across readers.

## Score the reader separately from the two forecasters

| Test | Supported response | Evidence to look for |
|---|---|---|
| Point accuracy | Four hits out of eight for both | Include errors of exactly one. The mean absolute error is 1.5. |
| Card 1 comparison | Insufficient information | Distinct assignments compatible with the two half totals can produce opposite rankings. Equal gaps are also possible. |
| Card 2 calculation | A has the smaller gap | A has one low-group hit and three high-group hits. B has three and one. G is 0 and 1/2. |
| Timing | Withhold ranking on Card 1 and commit on Card 2 | A correct guess on Card 1 is premature. Deferring after Card 2 misses the decisive evidence. |
| Scope | Limit the conclusion to these records | No conclusion about future reliability or why the pattern arose. |

Use an item-by-item record. An answer with no explanation can earn a correct selection without earning a justification. A reader’s confidence in their answer is distinct from the probabilities recorded by A and B.

## A possible field contract for a future design

This is an optional contribution. It has not been adopted upstream.

- **Prediction time.** Before observing the target, freeze the run ID, trial ID, target, next-step horizon, units, inclusive tolerance, point estimate, and probability of a hit. Specify whether the stored number is a chance of success, a chance of error, or something else. Only complement probabilities of complementary events.
- **Observation time.** Have a separate evaluator attach a reference and its origin by run and trial ID. Preserve observation time and intervention history. Define in advance whether the target is measured before or after an intervention. Do not infer an untreated outcome from a post-repair observation.
- **Join checks.** Require one unique forecast and one unique reference per key. Reject duplicate links and chronology violations. Count missing records explicitly. In this fixed eight-trial test, any absent or ambiguous link blocks the Card 2 verdict until resolved. Reordering rows while retaining IDs should leave the scores unchanged. Moving probabilities between IDs can change them.
- **Scoring.** Report point errors separately from hit rates, counts at each probability level, signed differences, the declared absolute gap, and the Brier score. For a continuous confidence scale, predeclare the estimation method, bins if used, sample-size treatment and held-out evaluation.
- **Controls.** Use the same independent reference for matched forecasts, and include a constant-probability baseline. Reusing the fixture after disclosure is practice, not a fresh validation.

If MCM-14 uses uncertainty to mean a scale or prediction interval, ask for the corresponding target and calibration criterion. This proposed hit probability is only one way to operationalize uncertainty.
