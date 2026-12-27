# Replay and scope

[Start here](README.md) · [Proof](proof.md) · [Referee report](report.md)

## Quick check

Open [explore.html](explore.html) locally. If your browser shows the HTML source, save the raw file first. It needs no network access. With Python 3.10 or newer, run

~~~sh
python3 -B check.py
~~~

The check uses rational coordinates on the unit circle. It builds each action by applying a partial shift twice, then compares the resulting dot products to the scalar formulas. The full grid has 61 settings on each axis, including both endpoints. Each of the 3,721 pairs is tested in both panels. The two squares in the first panel agree on the old space. The second panel compares a returning shift squared with zero. The maximum gap is 1 in both. The grid is a teaching example. The operator results are proved separately.

## Lean check

**Pinned input.** [Anthropic formal-math, isp-hilbert-spaces](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces) at `6bb031d7ecd6f25331359cd20e5d4333f389da9b`. The [source list](sources.json) records the Git blob IDs for 25 files, including the TeX, Lean sources, configuration and notices. It excludes the PDF and .gitignore. The review depends on the original declarations and does not bundle the upstream code.

Use Lean 4.34.1 and Mathlib [d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612). Start in this review directory. If you already have the pinned project and working dependencies, set `isp` to that project directory and skip the checkout and cache steps. These optional setup commands use a new directory, fetch dependencies and may require substantial disk space. As with any Lean project, review the source before building.

~~~sh
review="$PWD"
git clone --filter=blob:none --sparse https://github.com/anthropics/formal-math.git formal-math-14
git -C formal-math-14 sparse-checkout set isp-hilbert-spaces
git -C formal-math-14 checkout --detach 6bb031d7ecd6f25331359cd20e5d4333f389da9b
isp="$PWD/formal-math-14/isp-hilbert-spaces"
cd "$isp"
lake exe cache get
~~~

With dependencies ready and `review` pointing to this directory, run

~~~sh
cd "$isp"
lake env python3 -B "$review/replay.py" "$isp"
~~~

If Lean is already on PATH and LEAN_PATH points at the compiled dependencies, the equivalent direct command is

~~~sh
python3 -B "$review/replay.py" "$isp"
~~~

The direct command is the route tested here on Linux. [replay.py](replay.py) checks the source bytes, uses a fresh temporary output directory, compiles the upstream proof path and review modules with implicit variables disabled and warnings treated as errors, and checks the source bytes again. It neither fetches dependencies nor builds Mathlib. Preserve LF endings. The script checks the Lean version. The dependency environment remains the caller’s responsibility.

## What passed on 27 December 2026

* Upstream [Solution.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Solution.lean) and its prerequisites rebuilt from source. The three solution declarations printed only `propext`, `Classical.choice` and `Quot.sound`. [Challenge.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Challenge.lean) contains the statement placeholders used by the upstream comparator. The replay verifies its file hash and excludes it from compilation.
* [Copies.lean](Copies.lean) proves agreement, the exact finite norm gap and the product bound. [OneTail.lean](OneTail.lean) imports the published limit module, then proves transfer, the one-sided estimate, the geometric budget and a positive contraction witness. [Client.lean](Client.lean) derives the original [Statement.OnL2](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/Statement.lean#L13-L22). These checked results have the same three reported axioms.
* [Check.lean](Check.lean) traces the used constants in the kernel environment, starting at each proof. The shared part includes the tower, Lemma 3.2, the limit construction, fibers and splitting. Only the original uses `Tower.limit_step`, `Tower.no_invariant_subspace` and `IspMinimal.exists_no_invariant_subspace`. Only the alternate route uses `OneTail.witness`. The exact gap experiment is outside both proof paths. The dependency test positively checks the original path to ensure it can detect the declarations it rules out of the other one.
* The clean run compiled 15 upstream modules including the axiom script and four review modules. Lean 4.34.1, Python 3.12.3 and a prebuilt Mathlib cache were used. The cache’s Mathlib.lean, lean-toolchain and lake-manifest.json matched the pinned Git files and the eight transitive project revisions agreed. Compiled dependency bytes were not independently authenticated. No second kernel or upstream comparator was run.
* The browser smoke test exercised the default reading, both comparison modes, both endpoints, the input slider by keyboard and reset. The initial gap was 0.360, moving the target inside gave 0.000, and switching to the return example gave 0.600. These observations complement the exact grid check.

## Reading the evidence

The dependency check identifies shared work. It cannot establish independent discovery. Both proofs consume the same definitions. Reading the target against the theorem in prose remains a human mathematical check. The repeated-extension argument on the completed space in [the note](proof.md) is written mathematics. The Lean proofs concern the precise statements declared in the four local modules.
