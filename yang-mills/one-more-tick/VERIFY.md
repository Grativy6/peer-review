# Replay guide

[Overview](README.md) · [Module map](MAP.md) · [Upstream credit](SOURCES.md)

## Without Lean

[Play One More Tick](https://grativy6.github.io/peer-review/yang-mills/one-more-tick/explore.html) or open `explore.html` from the unpacked [ZIP](https://github.com/Grativy6/peer-review/raw/refs/heads/main/yang-mills/one-more-tick.zip). Run the hash inventory and independent finite controls in a fresh unpacking with Python 3.11 or later.

```sh
python3 -B verify.py
```

The [controls](checks.py) use rational numbers for 450 four-state pairs, 320 finite-clock comparisons and five one-sign count examples. Logarithm series with positive remainder bounds and integer square-root enclosures certify the seven displayed pairs of degree bounds. The browser rounds some large labels. These checks do not sample a Wilson path.

## The pinned environment

The new clients use Lean 4.36.0 (compiler 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9) and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The [published release](https://github.com/aslone186/yang-mills-mass-gap-lean/releases/tag/v1.0.0) supplies the source project and its pinned Lake manifest. Its ZIP has SHA-256 `9823b58b2e788c9ce8f56d095c032837ce427bb02f69a735c6ca8348b0b6850e`. Use the project directory YM_Gap_CP120_B20_v001 and keep these clients in a separate directory.

The inventory contains the ordered closure of 396 release source dependencies, their SHA-256 digests, the 21 client modules and 92 named dependency reports. The complete 3,107-module release inventory is a separate upstream verification. Checking these 21 clients does not in itself reproduce the entire release.

## Three levels of proof replay

Use the exact pinned Mathlib environment. To set up the required cached Mathlib imports for the probe clients, in the upstream project set the absolute path to the unpacked study as shown. Network access is needed for missing dependencies. These commands are for Bash.

```sh
probe=/absolute/path/to/yang-mills-probes
mapfile -t imports < <(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["mathlib"], sep="\n")' "$probe/inventory.json")
lake exe cache get "${imports[@]}"
```

1. **Mathlib only.** To replay just the eight independent modules with 49 reports, use `lake env python3 -B "$probe/verify.py" --only-mathlib`. This does not require the authors' compiled modules.
2. **Fresh Wilson prerequisites.** To elaborate and replay the 396 required source files before all 21 clients in a temporary build, run `lake env python3 -B "$probe/verify.py" --project "$PWD" --rebuild`. This path can take a long time and does not keep checkpoints. For repeated checks, keep a separately verified build of the upstream project.
3. **Existing upstream build.** Once the upstream modules are available, run `lake env python3 -B "$probe/verify.py" --project "$PWD" --lean`. This checks the dependency sources, then compiles and kernel-replays each client from scratch against the installed dependency objects. This mode relies on the existing upstream build for the source-to-object relationship. The audit and fresh replay of those objects were separate local work.

For a separate reproduction of the authors' integration procedure, read YM146_Report.md and verify_146.sh in the original release. Its default Lake target is historical. Do not treat it as the integrated revision 146 target. Our local run instead enumerates verification146/modules.txt, checks the pinned source bytes against the release, and elaborates and kernel-replays each entry. It then uses the release's final regression, audit, statement and crosswalk checks. It does not reissue the succession of historical release builds.

## Recorded results, 29 December 2026

The local source rebuild compiled and kernel-replayed all 3,107 modules in verification146/modules.txt. The original regression printout matched byte for byte. The authors’ final audit scanned 26,843 distinct theorem names and checked all 1,871 named targets. Their correspondence script reproduced 474 linked rows. The 64 upstream modules with compiler diagnostics had 79 warnings. The scanner’s 74 unsafe or partial entries were all non-theorems. This is a record of a separate rerun of the released code.

The 21 additional client modules produced 92 named theorem reports and passed kernel replay. The 49 reports with no release imports are a subset of those 92. These counts do not establish that the physical hypotheses hold.

## What the checks mean

The verifier requires every listed client declaration to appear in its axiom report with dependencies confined to propext, Classical.choice and Quot.sound. The Lean checker is the bundled kernel replay tool. It is not a second implementation of Lean. The clients prove mathematical implications. The following boundaries matter.

- The projection, one-rate and finite-matrix continuum theorems use the paper's actual Lean interfaces. Their premise that the uniform retained inequality holds is still a premise.
- The optimized degree uses exact real inequalities. Numerical integration, choice of a stable finite basis and simulation error remain separate.
- The two-tick operator theorem assumes the stated block forms, response equation and ceiling. The explicit finite spectral diagonalization and interpolation argument are supplied in prose.
- The positive-count theorem formalizes its kernel expansion, sharp shift bound within its class and continuous-state integral comparison. The conditional sampler and gauge interpretation are derived on paper.
- The stochastic realization of the two-mode examples is checked exhaustively on the displayed finite grid. The general sharpness limit and the narrower estimate using the true spectral edge use the displayed hand arguments.

The comparison covers one route through the conditional construction. The notes make no claim of independent validation of every mathematical translation in the release, general novelty, or resolution of the Millennium problem.

