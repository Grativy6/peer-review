# Two places to stop the pencil

[Review 20](README.md) · [Exact replay](check.py) · [Sign checks in Lean](Signs.lean)

The source is C. L. Dodgson, [*Condensation of Determinants, being a new and brief Method for computing their arithmetical values*](https://www.jstor.org/stable/112607), *Proceedings of the Royal Society of London* **15** (1866), pp. 150–155. [Original printing](https://upload.wikimedia.org/wikipedia/commons/b/b3/Condensation_of_Determinants%2C_Being_a_New_and_Brief_Method_for_Computing_their_Arithmetical_Values_%28IA_jstor-112607%29.pdf) · [Readable transcription](https://schnark.github.io/lewis-carroll/html/magazines/condensation-of-determinants.html) · [Project Gutenberg edition](https://www.gutenberg.org/cache/epub/37354/pg37354-images.html).

We checked the six-page facsimile. The Project Gutenberg edition already has both corrected results below. Its transcriber’s note mentions editorial corrections. These two readings have precedents. The surviving print does not tell us who introduced each discrepancy.

## Page 151 · A clean control

The four-by-four example reproduces all three derived tables, finishing with $-8$. Its last division is $(8·6-(-2)(-4))/(-5)=-8$.

## Page 152 · A row of numerators

In the [unrotated example](https://upload.wikimedia.org/wikipedia/commons/b/b3/Condensation_of_Determinants%2C_Being_a_New_and_Brief_Method_for_Computing_their_Arithmetical_Values_%28IA_jstor-112607%29.pdf#page=3), the first two rows of the four-by-four table are

```text
 5  −5  −3  −1
−3  −3  −3   3
```

The adjacent two-by-two determinants are $-30,6,-12$. This is exactly the row visible in the next table on the left. To finish that condensation we must still divide by the corresponding interior entries of the five-by-five input.

| | First | Second | Third |
|---|---:|---:|---:|
| Printed numerators | −30 | 6 | −12 |
| Divisors | 2 | 1 | −1 |
| Completed minors | **−15** | 6 | **12** |

The center zero elsewhere still blocks the last step. Move the first input row to the bottom as Dodgson does. The affected row has now dropped out of the three-by-three table. The two rows carried over are correct. The rotated computation returns **36**, verified independently by elimination. The shift of five rows is even, so the determinant keeps its sign.

## Page 155 · A sign that matters if you follow the prose

For the first system the initial pair is $(36,-72)$, hence $x=2$. Look at the [last two columns on p. 154](https://upload.wikimedia.org/wikipedia/commons/b/b3/Condensation_of_Determinants%2C_Being_a_New_and_Brief_Method_for_Computing_their_Arithmetical_Values_%28IA_jstor-112607%29.pdf#page=5). Their last two rows are

```text
−1  −2
 2   6
```

Their determinant is $-6+4=-2$. The [prose on p. 155](https://upload.wikimedia.org/wikipedia/commons/b/b3/Condensation_of_Determinants%2C_Being_a_New_and_Brief_Method_for_Computing_their_Arithmetical_Values_%28IA_jstor-112607%29.pdf#page=6) gives a positive 2 twice, but the worked layout directly below has **−2**. Carrying the positive entry through the next two updates produces a numerator determinant of −12 and thus $y=-1$. The table’s negative entry gives 12 and the correct $y=1$.

| System | Terminal pairs in order | Solution |
|---|---|---|
| Five unknowns | (36,−72), (12,12), (6,6), (3,3), (2,4) | (2,1,−1,1,−2) |
| Three unknowns | (−22,22), (−7,−14), (−3,12) | (1,2,4) |

Both solutions satisfy every original equation. These successes coexist with a missing guarantee about which equations can safely be discarded.

## Which claim is at stake?

On pp. 154–155 Dodgson retains the first equations and discusses protection from zeros after the first solve. [Appendix IV of his later treatise](https://schnark.github.io/lewis-carroll/html/math/an-elementary-treatis-on-determinants.html) also presents that rule. The assurance is sound for subsequent *interior divisions*. A guarantee for the *terminal quotient* needs a choice of rows. We show the distinction and supply a rule in [the proof](proof.md).

The division-free determinant identity remains valid when the center is zero. At a zero divisor the ordinary condensation quotient has numerator zero as well. No value can be obtained by dividing the identity at that point. For the identity and a modern proof see [Terence Tao’s Schur complement explanation](https://terrytao.wordpress.com/2017/08/28/dodgson-condensation-from-schur-complementation/). The review makes no priority claim about the identity or about pivot selection.

