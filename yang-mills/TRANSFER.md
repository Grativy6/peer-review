# Two readings, three readings and a hidden exchange

[Hallway theorem](README.md) · [Sources and translation](SOURCES.md) · [Replay](VERIFY.md)

**Question.** Can we keep the direction of the coupling when applying the scalar matching estimate in [Shabir, Gunara and Faizal, Hypothesis 4.2, p. 18](https://arxiv.org/pdf/2612.30552v1#page=19)? This note studies only the single-slice comparison within that hypothesis. It does not dispute their sufficient condition. Their Lemma G.31 already identifies the two-time defect, and their Theorem T.28 discusses Schur complements.

## What is measured

On the vacuum complement at physical time $\tau$ write the positive self-adjoint contraction as

$$
K=\begin{pmatrix} A&B^*\\ B&D\end{pmatrix}, \qquad
M_j=P K^j P \big|_{\operatorname{ran}P},\qquad M_1=A.
$$

Here $P$ is the projection onto the retained space and $D\le rI$ is a separately supplied hidden-space bound. Seek $K\le qI$ with $0<r<q<1$. This gives the energy target $m=-\log(q)/\tau$. All identities concern exact operators or their forms on every visible direction.

The first two useful residuals are

$$
R=M_2-A^2=B^*B,\qquad
W=M_3-AM_2-M_2A+A^3=B^*DB.
$$

Both follow from block multiplication, without assuming the compressed dynamics form a semigroup. In a stationary reversible slice representation, $\langle x,Rx\rangle$ equals the expected conditional covariance of the same real observable at times $-\tau$ and $+\tau$ given the middle slice. Indeed the joint expectation gives the two-time moment and the two conditional means both equal $Ax$. Estimating the whole form uniformly is an analytic task.

## Three sufficient tests at the same target

1. **Scalar.** Take $A\le aI$, $\|B\|\le c$ and $c^2\le(q-r)(q-a)$.
2. **Two times.** Require $R\le(q-r)(qI-A)$ as quadratic forms.
3. **Three times.** Require $(q-r)R+W\le q(q-r)(qI-A)$.

Each test implies the next. The first implication keeps the direction of $B$. The second uses $W\le rR$. Each suffices for the full bound. Both improvements can be strict, even for positive reversible finite Markov operators.

**Two times.** Put $z=Bx$ and $t=q-r$. For retained input $x$ and hidden input $y$, multiplying the desired nonnegative form by $t$ and replacing $D$ by $rI$ gives

$$
t\langle x,(qI-A)x\rangle-\|z\|^2 + \|ty-z\|^2.
$$

The second test is necessary and sufficient for a guarantee over **all** hidden completions under the cap alone. Necessity uses $D=rI$ and $y=z/t$. This completion need not respect additional restrictions such as a prescribed Markov kernel or a Wilson measure. [Lean](TwoTimes.lean) checks the form equivalence.

**Three times.** Use $0\le D\le rI$. The following difference is nonnegative, as can be seen by expanding both sides.

$$
\begin{aligned}
&r\big[t\|qy-z\|^2+\langle z,Dz\rangle-qt\langle y,Dy\rangle\big]\\
&= t\langle qy-z,(rI-D)(qy-z)\rangle\\
&\quad + q\langle ty-z,D(ty-z)\rangle.
\end{aligned}
$$

Divide by $r$ and add the slack of the third test on $x$. The result is $qt$ times the required full nonnegative form. [Lean](ThirdTime.lean) checks the third residual, the implication and the nesting.

## The four states

Observe states 1 and 2 separately and pool states 3 and 4. For $0\le s<1$ compare three symmetric stochastic matrices. Write $a_+=1+s$ and $a_-=1-s$.

$$
K_0=\frac18\begin{pmatrix}
6&0&a_+&a_-\\0&6&a_-&a_+\\a_+&a_-&6&0\\a_-&a_+&0&6
\end{pmatrix},
\quad
K_1=\frac1{24}\begin{pmatrix}
18&0&3a_+&3a_-\\0&18&3+s&3-s\\3a_+&3+s&18-4s&0\\3a_-&3-s&0&18+4s
\end{pmatrix}.
$$

For $K_2$ start from $K_0$ and replace the bottom-right numerator block by $\left(\begin{smallmatrix}4&2\\2&4\end{smallmatrix}\right)$. Each matrix preserves the constant vector, is connected for $s<1$, and is strictly positive as a quadratic form. The latter condition is stronger than entrywise nonnegativity. On the centered space the first two have lower bound $I/4$ and the third $I/8$.

Take the contrast vectors $u=(1,-1,0,0)$, $v=(1,1,-1,-1)$ and $w=(0,0,1,-1)$. In coordinates $xu+yv+zw$ the squared norm divided by two is $x^2+2y^2+z^2$. All three visible blocks act by $(3x/4,y/2)$. The coupling to $w$ is $sx/4$ for $K_0,K_2$ and $s(x+4y)/12$ for $K_1$. All three coupling norms are $s/4$. The hidden diagonal is $3/4,3/4,1/4$ respectively. Use the same valid cap $r=3/4$ in all three tests.

At target $q=15/16$ the scalar test fails for $s>3/4$. No fixed $q<1$ passes that scalar test uniformly as $s$ approaches 1. Yet the outcomes separate.

| Family | What the next reading gives | Uniform conclusion |
|---|---|---|
| $K_0$ | The mode $u+w$ has eigenvalue $(3+s)/4$ | No uniform positive gap as $s$ approaches 1 |
| $K_1$ | The residual lies in a different direction, and test 2 passes | Every centered eigenvalue is at most $15/16$ |
| $K_2$ | All of $M_1,M_2$ agree with $K_0$. Test 3 passes with the original cap. | Every centered eigenvalue is at most $15/16$ |

This is a statement about uniformity. For each fixed $s<1$ all three have a gap above their constant mode. On $u$, normalized by its squared norm, the second moments of $K_0$ and $K_1$ differ by $s^2/18$. The third moments of $K_0$ and $K_2$ differ by $s^2/32$. [FourStates.lean](FourStates.lean) and [HiddenExchange.lean](HiddenExchange.lean) check the coordinate formulas and inequalities. The stochastic and spectral interpretations are explained here.

## What remains essential

The hidden cap cannot be inferred from two or three visible moments in general. Even the entire visible time series misses a completely decoupled sector. The examples above make the stronger finite-time point with genuine coupling for $s>0$.

In the notation of the December preprint, take $K=T_K^b$, $q=e^{-\tau m}$, $r=1-\tau\gamma$, $a=1-\tau A_{\rm paper}$ and $c=\tau c_{\rm paper}$. The scalar test is then their single-slice matching inequality on p. 18, with strict hidden slack $r<q$. The alternative tests can replace that particular comparison if the stated moments and hidden bound are proved at the same physical scale. At $r=q$ the two-time condition alone loses its check on $A$, so this note does not extend it to that endpoint.

We have no proof of those estimates on a Wilson trajectory. There is also no claim that the alternate tests are easier to prove in that model. The examples show precisely what collapsing operator information to a norm can cost.

