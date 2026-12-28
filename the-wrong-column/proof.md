# Why the wrong column wins

[Review](README.md) · [Checked statements](WrongColumn.lean) · [Independent calculation](check.py)

## What is being compared?

Write $b_j$ for Lovelace’s $B_{2j-1}$, and $c(n,j)$ for the coefficient of that term in equation (8). Counting factors gives

$$
c(n,j) = \prod_{i=0}^{2j-2}\frac{2n-i}{2+i}
 = \frac{\binom{2n+1}{2j}}{2n+1}.
$$

In particular $c(n,n)=1$. Move the earlier terms to the other side. Then

$$
b_n = \frac{2n-1}{4n+2} - \sum_{j=1}^{n-1} c(n,j)b_j.
$$

The first five signed rows are as follows. Every coefficient in the right column multiplies an earlier stored value and is subtracted from the constant.

| $n$ | Constant | Coefficients in order |
|---:|---:|---|
| 1 | $1/6$ | none |
| 2 | $3/10$ | $2$ |
| 3 | $5/14$ | $3,5$ |
| 4 | $7/18$ | $4,14,28/3$ |
| 5 | $9/22$ | $5,30,42,15$ |

The exact sequence starts $1/6,-1/30,1/42,-1/30,5/66$. Thus replacing the fourth argument of row 5 with the second is invisible on this exact input. We ask how the same substitution behaves if rows store rounded answers.

## An all-precision theorem

Set $s=10^p$ for any integer $p\ge 1$. A tick is $1/s$. Keep all internal arithmetic exact. At each completed row, store either the floor or the ceiling of its value in ticks. There is only one choice for an integer. Write $a,b,c,d$ for those first four stored integers and $x,y$ for the two fifth outputs. Both readers use the same prefix. They may round their final results independently. The last term for $x$ is $-15d$ and for $y$ it is $-15b$.

**Claim.** In tick units the two answers straddle $5s/66$ and

$$
\left|x-\frac{5s}{66}\right| -
\left|y-\frac{5s}{66}\right| \ge \frac{386}{66}.
$$

This lower bound is sharp. The proof works whenever $s=30k+10>0$, which includes every positive decimal precision by induction. The grid $s=210$ gives a counterexample to dropping the grid restriction. There the first four entries are exact and both last reads see $-7$ ticks.

### A short calculation

Let $h=a-s/6$ be the first error. As $s/6=5k+5/3$, we have $h=-2/3$ or $1/3$. The next unrounded output in ticks, $3s/10-2a$, is already an integer. The second error is therefore $-2h$.

Call the rounding increments of rows 3 and 4 $q/7$ and $r/9$. They measure the change *at the store*, after using the preceding rounded inputs. Multiplying the two row equations through gives

$$
q=7c-5s/2+21a+35b,\qquad
r=9d-7s/2+36a+126b+84c.
$$

Both are integers since $s$ is even. Adjacent rounding gives $|q|\le 6$ and $|r|\le 8$. The last row has denominator dividing 11 in ticks, so its two rounding increments $u,v$ have magnitudes at most $10/11$.

The third error is $7h+q/7$. The fourth is $24h-(28/3)(7h+q/7)+r/9$. Substitute into the last row and collect terms. The signed errors $X=x-5s/66$ and $Y=y-5s/66$ satisfy

$$
X=381h+14q-\frac53r+u,\qquad
Y=-209h-6q+v.
$$

In particular, $X+Y=172h+8q-5r/3+u+v$.

**If $h=-2/3$**, the bounds above give $Y>0$ and $X+Y\le -344/3+48+40/3+20/11 < -386/66$. Hence $X<0$ and the difference of absolute errors is $-(X+Y)$.

**If $h=1/3$**, the same bounds give $Y<0$. For the sum we must remember that the rounding increments come from adjacent rows. Now $a=5k+2$ and $b=-k-1$, so

$$
r-3q = 9(d-4k-4+7c)+1.
$$

The rough upper bound is $8+18=26$. The largest integer at most 26 congruent to 1 modulo 9 is **19**. Thus $r\le3q+19$ and

$$
X+Y \ \ge\ \frac{172}{3}+3q-\frac{95}{3}-\frac{20}{11}
\ \ge\ \frac{23}{3}-\frac{20}{11}
\ =\ \frac{386}{66}.
$$

Consequently $X>0$ and the difference is $X+Y$. At six places the legal choices
$(a,b,c,d,x,y)=(166667,-33334,23811,-33339,75798,75723)$
give $66X=2668$ and $66Y=-2282$. This realizes equality. The witness uses mixed rounding. The default demonstration uses nearest rounding.

## Why six places repeat

For nearest rounding with ties toward positive infinity, raise the scale by $2310t$ for an integer $t$. The true first five answers in ticks change by

$$
(385,-77,55,-77,175)t.
$$

All increments are integers, so they pass through rounding unchanged. The two possible last source columns change by the same amount. Both signed errors in ticks, and the difference $b-d$, stay fixed. The scale change from $10^p$ to $10^{p+6}$ is a multiple of 2310 whenever $p\ge 1$. The six distinct rows show the least period is six.

| Places $p$ | V22 minus V24 in ticks | $66X$ | $66Y$ |
|---:|---:|---:|---:|
| 1 | 17 | 11038 | −5792 |
| 2 | 16 | 10456 | −5384 |
| 3 | 12 | 7672 | −4208 |
| 4 | 9 | 5506 | −3404 |
| 5 | 10 | 6088 | −3812 |
| 6 | 14 | 8872 | −4988 |

Only tick errors repeat. In the original units the error is divided by $10^p$. Both readers converge to the target.

## A control that does distinguish the reads

Hold $a,b,c$ fixed. Increase $d$ by one tick after storage and rerun only row 5. The unrounded responses change by $-15$ and zero. Nearest rounding commutes with these integer shifts. Even with new arbitrary adjacent choices, the differences lie in the disjoint integer ranges $[-16,-14]$ and $[-1,1]$. Each final rounding changes the result by less than a tick and the observed change is an integer.

This separates the two readers specified here. An arbitrary reader could be sensitive to the same perturbation for a different reason.

