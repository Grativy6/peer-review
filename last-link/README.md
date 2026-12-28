# The last link

**Can changing a weight after the destination change the best reading at the destination?**

Yes. In the five-dimensional example below, every polynomial gives the same reading at the chosen pair of vectors before and after the change. The optimum nevertheless drops from **1 to ½**. What changed is which polynomials obey the operator-norm budget.

[Try the example](https://grativy6.github.io/peer-review/last-link/explore.html) · [Lean proof](LastLink.lean) · [Importing checks](Check.lean) · [Exact arithmetic](check.py)

## What this checks

Terence Tao, [*A motivated explanation of the negative solution to the invariant subspace problem*, v2](https://arxiv.org/abs/2612.21477v2), 18 December 2026. See [Definition 5.1](https://arxiv.org/html/2612.21477v2#S5.E1) and the [remark immediately after (14.1)](https://arxiv.org/html/2612.21477v2#Thmremarkx11) on [page 27](https://arxiv.org/pdf/2612.21477v2#page=27).

**Verdict.** The forward inequality holds. Its reverse fails in general, as stated. The rescaling explanation leaves a gap for the **normalized** expression. Both sides of the displayed comparison are invariant under nonzero scalar rescaling. A weighted shift proves the non-reversibility directly. Tao explicitly sets this comparison aside. This review concerns the remark alone and makes no judgment on the main theorem.

## The cancellation

For a bounded operator $T$ on a complex Hilbert space, set

$$
R_m(T;v,w)=\sup_{p\in z^m\mathbb C[z],\ \|p(T)\|\le 1}
    |\langle p(T)v,w\rangle|.
$$

Here $R_0$ is ordinary reach and $R_2$ is modified reach. For $T\ne0$ the comparison is

$$
R_2(T;v,w) \ \ge\ B(T;v,w)
  := \|T\|^{-2} R_0(T;T^2v,w).
$$

Given an admissible $q$ on the right, take $p(z)=z^2q(z)/\|T\|^2$. Submultiplicativity makes $p$ admissible on the left. This works for any power $m$ with the corresponding normalization.

For $c\ne0$, the substitution $p(z)\mapsto p(z/c)$ identifies the admissible operators for $T$ and $cT$, preserving the required vanishing at zero. Thus $R_m$ at fixed vectors stays unchanged. Moving the first vector from $T^2v$ to $(cT)^2v$ multiplies the ordinary reach by $|c|^2$. The factor $\|cT\|^{-2}$ cancels it exactly.

The two raw reaches do have different scaling behavior. That observation can rule out a reverse comparison with the **unnormalized** ordinary reach. It gives no separation between $R_2$ and $B$.

## A direct test

Use the standard orthonormal basis of $\mathbb C^5$ and the shift

$$
 e_0 \xrightarrow{\ a\ } e_1 \xrightarrow{\ 1\ } e_2
     \xrightarrow{\ 1\ } e_3 \xrightarrow{\ t\ } e_4 \longrightarrow 0,
 \qquad 0<a\le t\le1.
$$

Take $v=e_0$ and $w=e_3$. Since all four weights are nonzero, the start vector and its first four iterates form a basis. This is also a block in [Definition 8.1](https://arxiv.org/html/2612.21477v2#S8.Thmtheorem1).

**Ordinary reach.** Both $\|T\|$ and $\|T^2\|$ equal one. We have $T^2v=a e_2$, so a contraction can contribute at most $a$. The choice $q(z)=z$ attains it. Thus $B=a$.

**Modified reach.** Write $p(z)=\sum b_k z^k$. The reading at the chosen pair is $a|b_3|$, independent of $t$. Applying the same operator to $e_1$ and looking at $e_4$ gives $t|b_3|$. Only the third power connects those coordinates, so no other coefficient can cancel that entry. Contractivity forces $|b_3|\le1/t$.

The two nonzero columns of $T^3$ have orthogonal images of lengths $a$ and $t$. Hence $\|T^3\|=t$ and $p(z)=z^3/t$ attains the bound.

| First weight $a$ | Last weight $t$ | $B$ | $R_2$ | Maximizer |
| ---: | ---: | ---: | ---: | ---: |
| ½ | ½ | ½ | 1 | $2z^3$ |
| ½ | ¾ | ½ | ⅔ | $4z^3/3$ |
| ½ | 1 | ½ | ½ | $z^3$ |

So the missing datum in this family is $\|T^3\|$. The two endpoint examples have identical raw pairings for **every** polynomial, the same vector $T^2v$, the same first two power norms and the same $B$. Any rule using just those observations must miss one value of $R_2$.

**How far can the reverse fail?** Put $t=a$. The ratio $R_2/B=1/a$ is unbounded even with $\|T\|=\|T^2\|=1$ in dimension five. If one only needs a strict example for the remark, the first line of the table suffices.

### A possible replacement for the last sentence of the remark

> The reverse inequality can fail. Take a five-dimensional forward shift with successive weights $1/2,1,1,1/2$ and test from $e_0$ to $e_3$. Its norm is one. The right side is $1/2$, attained by $z$, whereas $2z^3$ has operator norm one and gives modified reach one.

## Reproduce

The example opens directly in a browser and also works offline. The optional Python check uses only the standard library. It builds the matrices over the rationals, checks the column Gram matrices, the two witnesses and 165 scaled examples.

```sh
python3 -B check.py
```

For Lean, use a Mathlib project on Lean 4.33.1 at Mathlib commit [0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Run the following from that project with this directory supplied as an absolute path. Build output goes to a new temporary directory.

```sh
review=/absolute/path/to/last-link
out=$(mktemp -d)
lake env bash -ec '
  cd "$1"
  export LEAN_PATH="$2:$LEAN_PATH"
  lean -j2 -DwarningAsError=true -R . -o "$2/LastLink.olean" LastLink.lean
  lean -j2 -DwarningAsError=true Check.lean
  leanchecker --verbose LastLink
' review "$review" "$out"
```

The local run used an existing Mathlib build and the compiler directly. The bundled checker and Lean4Lean replayed the module from imports. Lean4Lean counted 57 declarations. The six reports in [Check.lean](Check.lean) listed only `propext`, `Classical.choice` and `Quot.sound`. The general inequality and rescaling proof work on complex inner product spaces. The example uses complex Euclidean space with its operator norm. The formal upper bound uses commutation with $T$, so it covers arbitrary polynomials, including nonmonomials.

**Scope and credit.** Review question proposed by Chris Pang. Hearthline (OpenAI Codex) performed the reading, mathematical analysis, formalization and tests on 26 December 2026. This is an AI-assisted technical note, with no author endorsement or priority claim. The v2 PDF checked had SHA-256 `08a82a66badfbb56f174eed9198f1e60180f77b9efa1207241fe1e97cdb11780`.
