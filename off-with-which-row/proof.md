# One choice, one turn, then either end

[Review 20](README.md) · [Endpoint proof](Endpoints.lean) · [Counting proof](Count.lean) · [Counterexamples](Twins.lean)

Let $A$ be an invertible $N$-by-$N$ matrix over a field and let $M=[A\mid -b]$. Assume that Dodgson’s ordinary divisions on this augmented table all succeed in its given order.

A solid minor uses consecutive rows and consecutive columns. We index rows and columns from zero. A square window of side $k$ starting at $(i,j)$ uses rows $i$ through $i+k-1$ and columns $j$ through $j+k-1$.

## Which denominators have already been checked?

For any square window let $D$ be its determinant and $C$ the determinant left by removing both outside rows and columns. Write $NW,NE,SW,SE$ for the four one-order-smaller corner determinants. The [Desnanot–Jacobi identity](https://terrytao.wordpress.com/2017/08/28/dodgson-condensation-from-schur-complementation/) gives

$$
D C=NW\cdot SE-NE\cdot SW.
$$

Start with the entries and take the empty determinant as 1. By induction every computed entry is a solid minor. The exact divisors for later entries are the determinants of the interior windows. Each such window can be extended one cell on each side. Thus our assumption on $M$ says precisely that every solid minor with

$$
i>0,\quad j>0,\quad i+k<N,\quad j+k\le N
$$

is nonzero. The last inequality allows the last coefficient column and excludes the constant column. Calling the same algorithm on $A$ alone would check fewer windows.

After $t$ eliminations, suppose $i$ rows have been deleted from the top and $t-i$ from the bottom. The coefficient block has side $N-t$ and starts at $(i,t)$ in $A$. Its determinant is the next pivot $P(t,i)$. Substitution changes only the constant column of the residual system.

**Interior safety.** Every strictly interior window of the smaller augmented table is also strictly inside $M$. Its coordinates shift by $(i,t)$ and none of its entries came from the updated constant column. Thus the inside divisions stay legal even for a choice that leaves $P(t,i)=0$. This is the distinction on page 155.

**Solving safety.** The remaining rows always have at least one solution, the true suffix of the original solution. For a residual system with $m$ unknowns, put $S=P(t,i)$. In its second terminal determinant $T$, the last column is the negative of a linear combination of the coefficient columns. Expand using linearity. Only the first coefficient column contributes, and moving it to the front contributes $(-1)^{m-1}$. Thus $T=(-1)^m S x_{t+1}$. A zero $S$ therefore gives $(0,0)$. We count a successful path only if every such pivot is nonzero.

## Why the first choice always exists

Apply the identity to the full coefficient matrix $A$ with $N\ge2$. The central determinant $C$ is nonzero by interior safety, or is the empty determinant. The two right-hand corners are precisely

- $NE=P(1,0)$ for dropping the last row,
- $SE=P(1,1)$ for dropping the first row.

If both vanished, the right-hand side would be zero while $\det(A)C\ne0$. These corners are on the middle column of the penultimate augmented table. For two unknowns that table is the input itself.

The Lean proof uses a second argument. If both minors vanished, the first row of the adjugate would vanish at its two ends. The identity $\operatorname{adj}(A)A=\det(A)I$ would force its middle entries to annihilate the invertible central matrix on the left. Those entries must vanish too, contradicting the first component of the product. See [endpoints](Endpoints.lean).

## The one-bit rule

Let the bit record whether $P(1,0)=0$. When true drop the first row, otherwise drop the last. On the next removal, choose the opposite end. From then on $0<i<t$ and

$$
i+(N-t)<N,\qquad t+(N-t)=N .
$$

The whole remaining coefficient matrix is now a checked interior window. Any later sequence of end choices preserves these inequalities. Every pivot is nonzero. The argument uses the already computed table and never calls for a numerical tolerance.

For $N\ge3$, fixing those first two choices leaves $N-3$ free choices. The $2^{N-3}$ distinct successful sequences thus obtained form a quarter of the $2^{N-1}$ possible full sequences. A failed prefix is counted together with all its possible continuations. This is a fraction of uniformly weighted histories, with no probability model on matrices.

## Sharpness with positive coefficients

Let $N\ge4$. Build an $(N-2)$-by-$N$ middle strip with entries

$$
H_{ij}=\binom{i+j}{i}, \quad 0\le i\le N-3,\quad 0\le j\le N-1.
$$

Change the first entry in the last row to 3. Call the first and last rows of this modified strip $u,v$. Let $e_1,e_2$ be the **first and second** standard unit rows. Add these two outside rows to the strip.

| System | Top | Bottom |
|---|---|---|
| A | $u+e_1$ | $v-2e_1+e_2$ |
| B | $u+e_2$ | $v-e_1$ |

All entries are positive integers. Choose a common solution whose first two components agree, for instance $(1,1,2,3,\ldots,N-1)$. Define the right-hand sides by multiplication. Both systems have the same right-hand side, row sums and column sums.

**Interior minors.** The change to column zero never enters an interior window. For a consecutive row range starting at row $r$ in the unmodified strip, factor $\binom{r+j}{r}$ from each selected column $j$. In successive rows $r+a$ the remaining polynomial in $j$ is

$$
\frac{(r+j+1)\cdots(r+j+a)}{(r+1)\cdots(r+a)}.
$$

The empty product is 1. The degrees are $0,1,\dots,k-1$ with positive leading coefficients. Passing from monomials to these polynomials multiplies the Vandermonde determinant by the product of those leading coefficients. The remaining determinant is positive because the column indices increase. The full middle strip on its final $N-2$ columns has determinant 1. Here $r=0$ and the factors $1/a!$ cancel the Vandermonde product for consecutive integers.

**Full determinants.** Subtract $u,v$ from their respective outside rows. On the first two columns the outside rows now have determinant 1 in both systems. Bringing the last row to the second position costs $N-2$ transpositions. Both original determinants are $(-1)^N$. All interior divisors match, as do the terminal pair and the exact solution.

**Forced choices.** In A, dropping the bottom row after the first substitution leaves two identical top coefficient rows. In B the same happens at the bottom if we drop the top row. The surviving choice in each system is therefore forced. Repeating it makes the other outside row coincide with its neighbor once both initial columns have been removed. At least two rows then remain since $N\ge4$. The second choice must be the opposite end. Every subsequent choice succeeds by the interior argument.

This proves equality in the quarter bound at every size $N\ge4$ over the rationals. It also proves the information lower bound. Any deterministic first choice from the common record, even with the solution supplied, fails on one system. One extra binary observation suffices, and zero cannot guarantee success.

## Proof boundary

Lean checks the general endpoint theorem, inheritance, schedule rule and lower count over fields. It checks the receipt collision and exact winning schedules for the four-variable pair. The all-size positive construction is a hand proof with [finite controls](check.py) through size ten. The window identity and the linearity step above explain how the historical algorithm meets the Lean hypotheses. They are not built into the Lean theorem as assertions about a machine.

