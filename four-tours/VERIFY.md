# Verification and replay

[Read the review](README.md) · [Mathematical details](PROOFS.md)

## Source and scope

Pablo Blanco and Doron Zeilberger, [*Counting (and Randomly Generating) Hamiltonian Cycles in Rectangular Grids*](https://mapletransactions.org/index.php/maple/article/view/27177), *Maple Transactions* 6(3), article 27177, 2026, [DOI 10.5206/mt.v6i3.27177](https://doi.org/10.5206/mt.v6i3.27177). We checked [the journal PDF, §§9–10, pages 7–8](https://mapletransactions.org/index.php/maple/article/download/27177/19847#page=7), [arXiv v1](https://arxiv.org/abs/2603.24315v1) and the [authors’ companion site](https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimhtml/volker.html) on 26 December 2026. The journal directs readers to the output as an empirical comparison. It does not claim that matching these statistics logically forces uniformity.

| Dependency | Verdict for this review |
| --- | --- |
| Counting and sampling on three rows | The elementary cut proof gives the bijection. The ideal branch rule telescopes to equal probabilities. |
| Agreement of numerical summaries | Insufficient to recover the sampling law. The examples are constructed alternatives. |
| Printed empirical panels | Exact statements conditional on the displayed rounding convention and 200 draws per panel. |
| Maple execution and the realized draws | No Maple runtime or original draw list was used. No claim of an implementation defect, historical bias or statistical misconduct. |
| Other grid widths, the full generating functions and asymptotics | Outside scope. |

The grid description is due to the paper’s use of R. Stoyan and V. Strehl, *Enumeration of Hamiltonian circuits in rectangular grids* (1995). For this width we give a direct verification. The completion-weight argument follows the method attributed in the paper to Nijenhuis and Wilf.

## What was read

The [input](https://sites.math.rutgers.edu/~zeilberg/tokhniot/inVolker4.txt) calls `Paper3(8,50,200,4)`. We use only the first two simulated rows of [the output](https://sites.math.rutgers.edu/~zeilberg/tokhniot/oVolker4.txt), for width 3. The displayed theoretical skewness differs from zero by less than 10⁻¹⁸. We use the exact binomial value zero.

In [Volker.txt](https://sites.math.rutgers.edu/~zeilberg/tokhniot/Volker.txt), look up the following identifiers. The companion code uses a canonical path ordering to store a cycle with its closing edge understood. We count each undirected cycle once.

- `Starters`, `Enders`, `AreComp`, `Followers`, `AlphaSS` and `SSdg` specify the boundary conditions and accepted transitions.
- `NuWalks`, `RandW`, `RandHP` and `AntiFindMatrix` give the intended probabilities and map a walk back to a tour. The program’s width argument comes first in the test.
- `FindOnes`, `FindMatrix`, `SumCol`, `Stat` and `CheckRandHP` define what was measured. `Stat` applies repeated logarithmic differentiation after centering, with variance normalized by sample size. Its fourth reported value is ordinary standardized kurtosis.
- `Paper3` calls the measurement separately for each column. We do not infer statistical independence. The sample output predates the retrieved version of the package. We cannot identify the exact code that generated it from that file alone.

### Source fingerprints

| Artifact | SHA-256 |
| --- | --- |
| Journal PDF | `3c1f84dcdd3e1396b8437d14cd97b0ef6657a5fecafedfc7b78a7622c12220dc` |
| arXiv v1 PDF | `ab342e3923301f8641bfa45424dfe6feb4eb03d2efc257e90c7ada456672d9a3` |
| Volker.txt | `5d77eda8d7d7bdcb9c3cb7733644b7bbba9593392c3c7c40acdd5313d7157d60` |
| inVolker4.txt | `a2f9f256548acffd84388c970915b3f3d67a3d97696456398ad958ab90ef4df5` |
| oVolker4.txt | `bcb9c227dbef5679ac06be11ab3507d934c547f04fa0e0897dd05fe14bd2ffd5` |

## Python and the browser

Run from this directory. The optional third command requires a user-supplied copy of the linked output in its original bytes.

```sh
python3 -B check.py
python3 -B supports.py
python3 -B check.py /path/to/oVolker4.txt
```

[check.py](check.py) uses a vertex-by-vertex search for 3 × n with n = 2 through 8. For 3 × 50 it compares the grammar histogram with the binomial coefficients. It independently checks the example edge sets for connectivity, vertex degrees and inside-cell counts by flood fill. It uses exact fractions for the four-atom law and for reconstruction of both integer vectors, including the reverse check against the original display intervals. It constructs example batches for every claimed number of distinct tours. No simulation or random seed is needed.

[supports.py](supports.py) uses repeated polynomial elimination and integral back substitution. It enumerates all 53,130 padded five-node sets and all 177,100 six-node sets per panel. The farthest node’s fourth-power contribution bounds its possible counts. A has 211,736 candidates including multiplicities, B has 175,839. Only one ordered count vector on increasing nodes survives for A and eight for B. Both implementations are by the same reviewer.

[The experiment](https://grativy6.github.io/peer-review/four-tours/explore.html) is self-contained. The displayed statistics are recalculated using ordinary floating point and rounded to five decimal places. The exact checks do not depend on browser arithmetic. In local headless Chrome we checked the controls at widths 320, 390 and 960 pixels, all 394 settings of pooled distinctness, and connectivity and degree two for all 400 displayed tours at the highest setting.

## Lean

Use Lean 4.33.1 with Mathlib at [0df444a360eaa60ab8c11dca51a86af692955474](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). From the root of a Mathlib project with those dependencies already built, run

```sh
lake env python3 -B /path/to/four-tours/replay.py
```

Append `--second /path/to/lean4lean` to add the independent kernel implementation. [replay.py](replay.py) builds in a fresh directory, checks the exact compiler version, treats warnings as errors, and checks the names replayed by the bundled kernel. It also rejects unexpected axioms in the importing examples. It does not install or fetch dependencies. The larger two finite checks can take several minutes.

| File | What Lean checks |
| --- | --- |
| [WidthThree](WidthThree.lean) | Legal missing-row codes correspond exactly to 24-bit words. Both measured counts follow. |
| [FourTours](FourTours.lean) | The uniform moments on the full word space and the four-atom probabilities. |
| [SharpDistance](SharpDistance.lean) | At least four words, a bound for every event and an event attaining the bound. |
| [FiveBins](FiveBins.lean) and [Panels](Panels.lean) | Integer obstruction for five bins and attainability on six words in each batch separately. |
| [Pivots](Pivots.lean) and [PoolBound](PoolBound.lean) | Lower bound of seven and a joint seven-word witness after reflecting the second measurement. |
| [Visibility](Visibility.lean) | A nonuniform law preserving the histogram and all 22-position marginals. The 23-position recovery theorem. |
| [Check](Check.lean) | Seven importing examples and 17 dependency reports. |

The physical grid argument, the interpretation of the Maple files, the decimal intervals, the interpolation of intermediate support sizes and the optional ¼ optimality argument are outside the Lean statements. No external calculation is supplied as a Lean axiom.

The eight proof modules passed the bundled checker and Lean4Lean from imports. The local Lean4Lean checkout at commit `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3` reported group counts 164, 82 and 60. The reports used only propext, Classical.choice and Quot.sound. These are software checks of AI-assisted work. No independent human referee is claimed.
