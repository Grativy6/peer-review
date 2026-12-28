# Replay the four checks

[Start](README.md) · [Report](report.md) · [Cross-project designs](reviewer-note.md) · [Proof](proof.md) · [Pins](routes.json)

## First minute

Open [the experiment](https://grativy6.github.io/peer-review/universal-set/explore.html). Python 3.10 or later runs the finite check with no dependencies.

~~~sh
python3 -B check.py
~~~

The script creates one pair of markers per directed cell and uses a row subset check and an intersection with each column’s gold markers. It tests all $1+2+16+512+65536=66067$ diagrams of sizes zero through four, and 294 prescribed size-17 diagrams (empty, all loops, all arrows, off-diagonal only, a cycle, and 289 individual arrows). Its disabled-swap control misses a requested loop. This is an independent implementation of the finite incidence calculation by the same reviewer. The theorem in [Price.lean](Price.lean) supplies the general result.

## Source identity

All paths below are relative to a separate parent directory `SRC`. Use the pinned Git revisions, with LF endings. The review packet includes our clients and scripts. It does not redistribute the papers, research repositories, caches or binaries.

| Folder under SRC | Upstream material | Lean | Modules rebuilt |
| --- | --- | --- | ---: |
| wilshaw | [leanprover-community/con-nf, 73f4033](https://github.com/leanprover-community/con-nf/tree/73f4033c7db83bce99c327606ad1ed9e947cd7f9) · ConNF.Model.Result | 4.37.0-rc1 | 61 |
| direct419 | Contents of the one top-level directory in [Al-Johar’s frozen 4.19 archive](https://github.com/zaljohar/TTT/blob/3b6176633b133bfc608e180534b6bf853b06530d/frozen/TTT-Direct-Omega-Lean.zip) · Direct.lean | 4.19.0 | 44 |
| boffa419 | [HANSON-PROOF, complete, bcb81cc](https://github.com/zaljohar/HANSON-PROOF/tree/bcb81ccb81ffd0057407eeb32d38b8684fc2af22) · Boffa.NewFoundations | 4.19.0 | 268 |
| zff | [ZF_F, 484bd67](https://github.com/zaljohar/ZF_F/tree/484bd6715ce976b3f4e800f135698351d5a187a4) · ZFF.lean | 4.36.0 | 59 |
| zc/ZC-Sandbox | [ZF_F, zc-sandbox-audit, 04045a0](https://github.com/zaljohar/ZF_F/tree/04045a063ec7c720844f242391b6fed16a8c80db) · ZCNF.lean | 4.36.0 | 241 |
| zc/ZC-NF-Encoding-Audit | Same pinned checkout · [Endpoint.lean](https://github.com/zaljohar/ZF_F/blob/04045a063ec7c720844f242391b6fed16a8c80db/ZC-NF-Encoding-Audit/Endpoint.lean) | 4.36.0 | 6 |

The [archive](https://github.com/zaljohar/TTT/raw/3b6176633b133bfc608e180534b6bf853b06530d/frozen/TTT-Direct-Omega-Lean.zip) has SHA-256 `4ab8b4c7aedc0afe2a6e5e73b88738a1c341105f64b7b2e0bb73922398370c49`. Put Direct.lean immediately inside direct419. The complete branch of HANSON-PROOF contains the NF corollary. Substituting main does not reproduce the check. There are two different revisions of ZF_F. Keep them separate.

The six source groups total **679 upstream module builds**, excluding the review clients. This count includes shared material. Eleven files in the rebuilt external and coded selections have identical SHA-256 content. We compared the 44 Direct proof files against the repository’s 4.36 version and found 39 byte matches. The five changed modules are Coding, Compatibility, GraphLaws, Power and Profiles. For the 268 Boffa dependencies, 250 matched the [4.36 branch](https://github.com/zaljohar/HANSON-PROOF/blob/16da2f2cc821b6ba4396272d7e87bd7c9d83852e/Boffa/NewFoundations.lean) byte for byte. In the latter NewFoundations file the only difference was a proof rewrite. These comparisons are source checks, not a replay of those two newer ports. We did not reproduce the separate kernel-export runs advertised by the projects.

## Running a track

Use the exact Lean release on PATH. With elan, set ELAN_TOOLCHAIN to that release and check `lean --version` in the shell you use. The typed and bridge tracks need compiled Mathlib and its dependencies on LEAN_PATH. Their Mathlib commits are [31ce06ea](https://github.com/leanprover-community/mathlib4/tree/31ce06eaadf4a200c0e1407c5f10953cf606b8f8) and [c44e0c8e](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b), respectively. Use an otherwise clean dependency environment. The other tracks use Lean’s standard distribution alone. Do not combine their namespaces or load an older build of the same proof on LEAN_PATH.

Example commands with absolute paths. Set REVIEW to the folder containing this file, SRC to the input parent, and select the dependency environment separately for each version.

~~~sh
# In a prepared Mathlib 4.19.0 checkout
lake env python3 -B "$REVIEW/replay.py" bridge "$SRC"

# In a prepared Mathlib 4.37.0-rc1 checkout
lake env python3 -B "$REVIEW/replay.py" typed "$SRC"

# With the official Lean 4.36.0 on PATH
python3 -B "$REVIEW/replay.py" external "$SRC"
python3 -B "$REVIEW/replay.py" coded "$SRC"
~~~

We tested the direct form with environment paths already supplied, using three parallel compilation slots on Linux. The [driver](replay.py) invokes the [module builder](rebuild.py). Neither downloads software. Review source before compiling because Lean can execute elaborator code. Each track uses a fresh temporary output directory. The builder follows ordinary imports in the pinned source trees. Its small import scanner is specific to these inputs. Expected counts and digest checks protect against omissions in these runs.

For each group, sort the relative Lean paths lexicographically, put one space between each path and the lowercase SHA-256 of its bytes, terminate every row with LF, and hash that concatenation as UTF-8. [routes.json](routes.json) gives the expected results. The script checks the selected inputs before and after compilation. These checks rely on the local environment, not on authenticated dependency binaries.

## Results on 28 December 2026

| Track | Review clients and checks | Result |
| --- | --- | --- |
| bridge | [Bridge](Bridge.lean), [Names](Names.lean), [Swaps](Swaps.lean), [Reservoir](Reservoir.lean), [Diagonal](Diagonal.lean), [Matrix](Matrix.lean), [Window](Window.lean), [Controls](Controls.lean), [Check](Check.lean), [Price](Price.lean) | Passed |
| typed | [TypedCheck](TypedCheck.lean) · two witnesses to the same P7 instance with an inhabited pair domain | Passed |
| external | [ExternalCheck](ExternalCheck.lean) · model and excluded diagonal Separation | Passed |
| coded | [CodedCheck](CodedCheck.lean) · object-level consistency, numeral coding and named deduction transfer | Passed |

All review clients compiled with warnings treated as errors. All requested client axiom lists were subsets of `propext`, `Classical.choice` and `Quot.sound`. The upstream 4.19 Boffa build produced one unused-variable warning. The first version of our report parser expected a short theorem name where Lean printed a qualified name. We corrected the print targets and ran all four tracks again. No upstream source was changed.

The typed upstream modules used the project’s explicit variable settings and the normal kernel. The other upstream groups and review clients ran with trust level zero. We reused local compiled Mathlib dependencies for the two matching releases, building two missing Mathlib 4.19 modules from the pinned source. No additional kernel, external comparator or hardware experiment is claimed.
