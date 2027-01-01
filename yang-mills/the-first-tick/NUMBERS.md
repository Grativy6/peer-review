# Reading the first tick

[Overview](README.md) · [Wilson comparison](PROOF.md) · [Walk counter](walk.py) · [Half-time check](half.py)

## 1. The curve

In the [Fourier representation](PROOF.md#6-compute-the-limit-profile) write $D=\sum_{j=1}^3(2-2\cos\theta_j)$ for the spatial symbol and take the three spatial angles uniform on $[-\pi,\pi]^3$. Set
$$
z=\frac{2}{D+2+\sqrt{D(D+4)}}=e^{-\eta},\qquad \eta=2\operatorname{arsinh}(\sqrt D/2).
$$
For $D>0$ the lag-$k$ coefficient of $1/(D+2-2\cos\theta_0)$ in the time angle is $z^k/\sqrt{D(D+4)}$ by the geometric series. Summing the three symmetric spatial contributions replaces the numerator $w_1+w_2$ inside the integral by $2D/3$. The origin has zero measure. Consequently
$$
2Q(k)=\frac43\mathbb E\!\left[\sqrt{\frac{D}{D+4}}\,z^k\right]
=\frac43\mathbb E\!\left[\frac{1-z}{1+z}z^k\right],\qquad M(k)=(2Q(k))^2.
$$
At zero the amplitude is one. The formula is a positive mixture of powers. The square is another such mixture, for the product of two independent factors under the reweighted probability law. It is strictly decreasing and tends to zero. An elementary bound follows from $(k+1)(1-z)z^k\le1-z^{k+1}$. Also $z(1-z)/(1+z)\le3/16$ by completing the square, so $M(1)\le1/16$ even before doing numerical work.

Each finite normalized return has a probability law on transfer values $[0,1]$. Convergence at all integer lags gives weak convergence of those laws by polynomial approximation of continuous functions. Thus for any **fixed** $s>0$ the interpolation by the physical transfer power $S^s$ has limiting return $M(s)$ given by the same formula with $z^s$. This defines the fractional tick. It is unrelated to how a plotting program connects sampled data.

## 2. Independent integer enclosure

Use a simple nearest-neighbor walk on the four-dimensional lattice. Put $\phi=\frac14\sum_{j=0}^3\cos\theta_j$ so $\sum w_j=8(1-\phi)$. Let $p_j(v)$ be the probability of reaching $v$ in $j$ steps. Expanding the geometric series to an even cutoff $m$ gives
$$
\left|Q(k)-\frac12\sum_{j=0}^{m-1}\left[p_j(k e_0)-p_j(k e_0+e_1)\right]\right|
\le\frac12 p_m(0).
$$
The remaining integrand is the original multiplier times $\phi^m\cos(k\theta_0)$. The power is nonnegative and coordinate symmetry gives the factor $1/2$ after bounding the cosine by one.

[walk.py](walk.py) interleaves two planar walks. In either plane the sum and difference coordinates follow independent one-dimensional sign walks. Counts are integers and probabilities have denominator $8^j$. The script bounds $Q$ before squaring and rounds the final endpoints outward. Run with Python 3.11+ and assertions enabled.

~~~sh
python3 -B walk.py 1536
~~~

[Output](precise.txt) for selected lags. These are bounds on the limiting correlation, on a zero-to-one scale.

| Ticks | Lower | Upper |
|---:|---:|---:|
| 0 | 1 exactly | 1 exactly |
| 1 | 0.018974827847 | 0.018975017028 |
| 2 | 0.000497501878 | 0.000497532512 |
| 3 | 0.000020467763 | 0.000020473978 |
| 4 | 0.000001464370 | 0.000001466033 |
| 8 | 0.000000002849 | 0.000000002924 |

[check.py](check.py) separately tests the counts against direct walks to ten steps, compares open and periodic curl projections by ordinary linear algebra on small boxes, compares Fourier entries, and integrates the three-angle formula numerically. The numerical comparisons are checks only.

## 3. Bounding the half crossing without a fitted exponential

Let $s_*$ solve $M(s_*)=1/2$. There is only one such point. For $s\in(0,1/4]$ use the product midpoint rule with $n$ points per axis on $[0,\pi]^3$ for the **amplitude** $2Q(s)$. Its absolute quadrature error is at most $\pi/n^2$.

To check this bound, freeze two angles and vary the third $\theta$. Put $u=\tanh(\eta/2)$, $g(\eta)=u e^{-s\eta}$. Then $g'=e^{-s\eta}[(1-u^2)/2-su]$, of magnitude at most $1/2$. Also
$$
e^{s\eta}g''=s^2u-(u/2+s)(1-u^2).
$$
Dividing the second term by $u>0$ makes it strictly decreasing. Therefore $g'$ decreases and then increases, and its total variation is at most $1/2+2s\le1$.

With $D=A+t$ for $A\ge0$ fixed and $t=2-2\cos\theta$, the squared derivative of $\eta$ is $t(4-t)/[(A+t)(A+t+4)]$. It is at most one and unimodal. Its logarithmic derivative in $t$ is
$$
\frac{A}{t(A+t)}-\frac{A+8}{(4-t)(A+t+4)}.
$$
The first term decreases and the subtracted term increases. At $A=0$ use the right limit at zero. Thus $\eta'$ has variation at most two. The variation of $(g\circ\eta)'$ is at most $1+2/2=2$ by the product bound. On a cell of width $h$, subtract the tangent at its center and integrate the remainder. Each half contributes at most $h^2/8$ times the variation of the derivative on that half. Divide by $\pi$ for the uniform mean, sum across the three axes by telescoping and multiply by $4/3$. This gives the asserted bound.

[half.py](half.py) uses integer square roots, half-angle recurrence for the cosines, and repeated square roots for the dyadic powers, with both endpoints rounded outward. It uses $22/7$ in place of $\pi$ in the error budget. At $n=256$ the lower amplitude at $697/4096$ has square above one half. The upper amplitude at $1395/8192$ has square below one half. [Exact outputs](half.txt).

$$
0.170166015625 < s_* < 0.1702880859375 .
$$

At any fixed positive distance on either side of $s_*$ the fractional returns eventually bracket half strength. Monotonicity then gives a physical half time $(s_*+o(1))a$. If only whole ticks are recorded the first observation below half is eventually tick one.

## 4. How a slow tail survives this calculation

At large $s$ the integral is dominated by spatial frequencies near zero, where $\eta\sim|\theta|$ and $(1-z)/(1+z)\sim|\theta|/2$. Under $\theta=u/s$, dominated convergence applies with bound $C|u|e^{-c|u|}$ since $\eta\ge c|\theta|$ on the cube. Radial integration gives
$$
Q(s)\sim\frac{1}{\pi^2s^4},\qquad M(s)\sim\frac{4}{\pi^4s^8}.
$$
This describes the tail of the **limiting tick profile**. An absolute comparison allows an error larger than that small tail. Substituting $s=t/a$ in this asymptotic does not prove that the interacting return is proportional to $a^8$ at fixed physical time.

An elementary spectral model illustrates the obstruction. In fixed units let $0<a<1$ and use
$$
R_a(k)=(1-a)e^{-ak}M(k)+a e^{-m_a a k}.
$$
The first summand puts the background spectral edge at energy one. The added mode has weight $a$ and physical energy $m_a$. Use a direct sum with a single vacuum and no other sectors. Both $m_a=1$ and $m_a=a$ reproduce the limiting tick curve uniformly in absolute error, by cutting at a large fixed lag and then using monotonicity. At fixed positive physical time the total return tends to zero in both. Their nonvacuum spectral edges are exactly 1 and $a$. This example is independent of the Wilson action.
