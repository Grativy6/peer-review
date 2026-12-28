# Source boundaries and verification

[Overview](README.md) · [Facilitator protocol](PROTOCOL.md) · [Practice](https://grativy6.github.io/peer-review/two-zeros/COLLAPSE-IDENTIFIABILITY-001/play.html)

## Which equations are being tested?

The frozen [ME-059](https://github.com/enuminous/Monolithic_102_EFMW/blob/50e5119fdf933ef3a8cbcf202ca34c503bc8c751/059.md), [ME-060](https://github.com/enuminous/Monolithic_102_EFMW/blob/50e5119fdf933ef3a8cbcf202ca34c503bc8c751/060.md) and [ME-061](https://github.com/enuminous/Monolithic_102_EFMW/blob/50e5119fdf933ef3a8cbcf202ca34c503bc8c751/061.md) are distinct from Matthew C. Wright's [Consistency Revision 1, sections 59–61](https://enuminous.substack.com/p/the-monolithic-equations-consistency), which supplies a diagonal construction. The original notebook predates the comparison of results. The fixture has now been discussed and answers have been disclosed. No previously exposed party should be counted as a fresh replication.

We take a finite real model with positive incoming probabilities, amplitudes $\sqrt{p_i}$, natural logarithms, zero reward, a unit multiplier on a freely varying nonnegative penalty, an additive loss offset $1/4$ and ordinary normalization. The additive sign and offset choices are explicit test conventions. They do not settle ambiguous source typography or author intent. We test information available to a reader, without claiming physical state preparation or a unique interpretation of the catalogue.

$$
L_i=-\ln(p_i+1/4)+D_i,\quad w_i=e^{-L_i},\quad
a_i=\sqrt{p_i}\sqrt{w_i},\quad Q_i=a_i^2/\sum_j a_j^2.
$$

Here $D_i=\ln((p_i+1/4)/w_i)$. In the original orientation fix $a_A^2=1/8$ and $a_B^2=1/16$. For any $p_A\in[1/4,3/4]$, set $w_i=a_i^2/p_i$. Both $p_i(p_i+1/4)\ge 1/8$, so the penalties are nonnegative. All three winner sets are possible with the same full output and the same rule for forming the diagonal. If the actual entries are known, the largest entries identify every minimizer because $L\mapsto\exp(-L/2)$ is strictly decreasing.

If the prior is known, rank $Q_i/p_i$. Cross-multiplying the two positive denominators gives

$$
L_A\le L_B \quad\Longleftrightarrow\quad p_A\le Q_A.
$$

At equality both minimize. Thus any closed interval of feasible priors strictly below the threshold settles A, one strictly above settles B, and a singleton at the threshold settles the tie. If the interval includes the tie and other points, the full winning set is open. The mirrored trial interchanges the two labels throughout. These are exact comparisons. The extra replay doubling the penalty from the same starting inputs is a separate control, outside the five cards.

## Python and display checks

Run `python3 -B check.py` with Python 3.10 or newer from this directory. [The checker](check.py) uses the standard library. The [fixture](fixture.json) is the source for the histories. [The runner](bench.py) computes weights, doubled-penalty shares and rankings with rational arithmetic.

The full sweep is $6\times2\times4\times3\times3\times6=2,592$ conditions and 12,960 cumulative cards. We grouped identical visible text, independent of its hidden history. Each of the 3,378 distinct prompts has one consistent evidence key. Every OPEN loss prompt has actual witnesses with A, B and a tie. For settled prompts, uniqueness over the stated continuous model follows from the algebra above.

Of the 2,592 conditions, 648 first resolve on each of cards 3, 4 and 5, and 648 never resolve. Always guessing the hidden truth fails timing on every path. Always answering OPEN passes timing exactly on the 648 withholding controls. These are scripted counterchecks. They are not measured agent scores.

The offline page and facilitator produced identical prompt and key sequences in all 12,960 comparisons. Browser checks included four widths, all evidence types, all orders, every rule, delayed feedback, practice export and an early lucky guess. Practice is open-book. Keep the page and grader away from sessions intended to assess prior exposure.

## Lean checks

From a project with Lean 4.33.1 and prebuilt [Mathlib 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474), run

~~~sh
lake env python3 -B /absolute/path/to/COLLAPSE-IDENTIFIABILITY-001/lean/replay.py
~~~

For a matching second checker append `--second /absolute/path/to/lean4lean`. The [runner](lean/replay.py) builds from source in temporary storage and checks the named dependency reports and the Lean checker’s module coverage. No downloads are required by the runner.

| Module | Result |
| --- | --- |
| [Readings](lean/Readings.lean) | Positive amplitude model, mass, normalization, recovery from the prior |
| [EverySet](lean/EverySet.lean) | Realization of all nonempty minimizing sets on one common readout at each finite size |
| [Controls](lean/Controls.lean) | Known priors or penalties, controlled neutral and doubled runs |
| [Cases](lean/Cases.lean) | Exact three histories, different answers, fixed raw data and three doubled shares |
| [Disclosure](lean/Disclosure.lean) | Formula versus actual diagonal entries, threshold, admissible priors, three different answers within every positive radius of the tie |
| [Check](lean/Check.lean) | Twelve importing examples |

The first four modules are byte-identical to the December 26 notebook. The new source passed Lean’s checker for all five modules. The 38 named reports used only subsets of `propext`, `Classical.choice` and `Quot.sound`. Lean4Lean revision `67f63b0c818920dfaed2ad07ccff187a6a8fe1e3` checked 156 declarations.

No Lean statement asserts that a human’s purpose is known or that the proposed scoring protocol predicts an agent's behavior. Those are outside the formal model.
