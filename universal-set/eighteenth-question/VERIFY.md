# Replay the study

[Introduction](README.md) · [What was reviewed](report.md) · [Proof](proof.md) · [Navigation](MAP.md)

Open [the experiment](https://grativy6.github.io/peer-review/universal-set/eighteenth-question/explore.html). It uses no remote assets or runtime dependencies. Coordinates in the puzzle start at 1. The source uses indices starting at 0.

## Finite cross-check

Run in this directory with Python 3.10 or newer.

~~~sh
python3 -B check.py
~~~

The [cross-check](check.py) solves the level equations by setting the first row at level zero, propagating along a spanning tree and testing every edge. Negative temporary levels are harmless since adding one common offset preserves every difference. This oracle does not assume the row-or-column theorem. For each sheet the program also compares the actual projections of all valid squares with a separate component-merging test.

| Size | Full squares tried | Valid | Refuted by three | Fixed sheets tried | Separating sheets | Optimal sheets | Minimum adaptive by tree search |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 2 | 2 | 0 | 2 | 1 | 1 | 1 |
| 2 | 16 | 6 | 10 | 16 | 5 | 4 | 3 |
| 3 | 512 | 14 | 498 | 512 | 205 | 81 | 4 |
| 4 | 65,536 | 30 | 65,506 | 65,536 | 36,317 | 4,096 | Not searched |

For size 17, we generated all 262,142 **valid** squares using the proved form. Two use 17 answers. The other 262,140 use 18. The fixed cross gives 262,142 distinct receipts. Separately, we tested 289 single-cell flips from one uniform input, one explicit shortcut and the hidden-flip pair. These are bounded computations. We did not enumerate all $2^{289}$ inputs.

## Chat-Hearthline’s count

The [transcript note](transcripts.md) explains the two cases and the exact scope of the Lean result. Run the additional finite check from this folder.

~~~sh
python3 -B check_transcripts.py
~~~

For sizes 1 through 4 the program examines every full square. It finds 2, 6, 14 and 30 distinct ordered transcripts respectively. Every transcript contains one valid square. At size 4, two shorter histories have 4,095 invalid companions apiece and the other 28 have 2,047 apiece. Asking a repeated question at size 3 changes none of the 14 group sizes. Both arrow replay commands below now compile [TranscriptCount.lean](TranscriptCount.lean) and check its seven axiom reports.

## Arrow theorems · Lean 4.19.0

Use a trusted, prepared [Mathlib checkout at c44e0c8](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b). The shell examples below assume an absolute path for each directory, Python 3, and `lean --version` already selecting 4.19.0. In a Mathlib shell, `lake env` supplies the path of the compiled dependencies. Keep the release's project packages and toolchain together.

* Set `STUDY` to this directory. Set `DIRECT` to the directory containing `Direct/Syntax.lean` and `Direct/Binders.lean` inside [the frozen TTT archive](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/frozen/TTT-Direct-Omega-Lean.zip). The archive SHA-256 is `4ab8b4c7aedc0afe2a6e5e73b88738a1c341105f64b7b2e0bb73922398370c49`.
* For the optional second interface, set `BOFFA` to the [HANSON-PROOF complete revision bcb81cc](https://github.com/zaljohar/HANSON-PROOF/tree/bcb81ccb81ffd0057407eeb32d38b8684fc2af22), the parent of `Boffa`. Set `BUILD` to a **new**, absent directory for the compiler output. The builder is [the first study's script](https://github.com/Grativy6/peer-review/blob/e4f8eed551227b91c8ddb9fb5fa55124b04eb77f/universal-set/rebuild.py) in the parent folder. Its SHA-256 is `4d63b2868fdde23c74b612a562cea24f5c5469e5a90acfb2e07b5312352992af`.

Run either the short track or both interfaces from the prepared 4.19 Mathlib project.

~~~sh
lake env python3 -B "$STUDY/replay.py" "$DIRECT"
~~~

~~~sh
lake env python3 -B "$STUDY/../rebuild.py" "$BOFFA" "$BUILD" Boffa.NewFoundations --trust-zero --jobs 3
lake env python3 -B "$STUDY/replay.py" "$DIRECT" --boffa "$BOFFA" --lib "$BUILD"
~~~

The [runner](replay.py) checks the two Direct source hashes and, if selected, the Boffa endpoint source hash. Use the matching fresh build for the Boffa path. An endpoint hash alone cannot authenticate every imported object. The runner builds the two Direct modules and the review files in temporary output with warnings treated as errors. It requires the expected axiom reports and the four computations below.

| Input | Actual pass | Cells read | Inferred square passes | Exactly the input |
|---|---|---:|---|---|
| Uniform | true | 17 | true | true |
| Rows | true | 18 | true | true |
| Columns | true | 18 | true | true |
| Hidden flip | false | 18 | true | false |

## Sine · Separate Lean 4.34.1 check

From a prepared [Mathlib d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) checkout selecting 4.34.1, run

~~~sh
lake env python3 -B "$STUDY/replay.py" --strip
~~~

## What was actually run

On 28 December 2026, Hearthline ran Python 3.12.3 under Ubuntu 24.04, used the two cached Mathlib releases and built the missing 4.19 Mathlib modules `Order.Filter.Germ.Basic` and `Tactic.DeriveCountable` in a temporary overlay. The local runs used absolute compiler search paths instead of invoking Lake. The Boffa import closure was freshly built from 268 source files. The nine 4.19 review modules and the separate 4.34.1 sine file compiled with `--trust=0`. The 31 requested proof reports used only subsets of `propext`, `Classical.choice` and `Quot.sound`. The computations are extra checks, separate from the proofs.

The upstream 4.19 Boffa build emitted an unused-variable warning for `hp` in `InternalTermExtensions.lean` at line 62. No review file emitted a warning.

The browser view was tested on the hidden flip and its repair, both directions of reconstruction, the uniform early stop, the fixed sheet and the sine controls. Displayed sine values are rounded. No secondary kernel, independent third party, 4.36 port or physical experiment was part of this run.
