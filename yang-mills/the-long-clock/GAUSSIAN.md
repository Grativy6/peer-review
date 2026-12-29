# Same pair law, different update

[The Long Clock](README.md) · [Move the controls](https://grativy6.github.io/peer-review/yang-mills/the-long-clock/explore.html) · [Wilson derivation](MOTION.md)

## The experiment

Take an infinite real Gaussian chain with covariance $\sigma^2 q^{|i-j|}$, where

$$
x=ma,\quad q=e^{-x},\quad \sigma^2=\frac{q}{\beta(1-q^2)},\qquad m,a,\beta>0 .
$$

The normalized coordinate has physical decay rate $m$. A second system consists of just two adjacent coordinates with exactly their marginal law. Use the same coordinate and product kinetic convention in both systems. For both, average the squared change over a full Gaussian draw of the momenta and an **exponential** duration with root mean square $s$. The mean duration is $s/\sqrt2$. Normalize by the coordinate variance and put $B=\beta s^2$. A change of normalization from this signal to its heated version cancels in the ratio.

The [earlier timing experiment](https://github.com/Grativy6/peer-review/blob/f1381d93e081ef5a726b6790c5a8aac04755f497/yang-mills/six-routes/UPDATE.md#5-a-clock-can-miss-real-motion) used fixed and uniform durations. We choose the exponential distribution here because its cosine average at frequency $\omega$ is exactly $1/(1+s^2\omega^2/2)$ by integrating the exponential density. The update is exact Hamiltonian evolution. This measures one move, not the integrated autocorrelation time of an algorithm.

## Pair only

The variances in the sum and difference directions are $\sigma^2(1+q)$ and $\sigma^2(1-q)$. A Gaussian normal coordinate of variance $v$ has frequency $1/\sqrt v$. The endpoint's shares of the two variances are $(1\pm q)/2$. Thus

$$
M_{\rm pair}=(1+q)\frac{B}{B+2q/(1-q)}
             +(1-q)\frac{B}{B+2q/(1+q)} .
$$

At $B=t/a$ for fixed $t>0$, the limit is $2tm/(2+tm)>0$.

## Whole chain

The stationary chain has normalized spectral weight and squared frequency

$$
P(\theta)=\frac{\sinh x}{\cosh x-\cos\theta},\qquad
\omega^2(\theta)=2\beta(\cosh x-\cos\theta).
$$

The first expression follows by summing the geometric covariance series. The second is the inverse of $\sigma^2P$. For a rigorous infinite-volume reading one can take periodic circulant precision matrices with this symbol, compute the central variance and displacement by discrete Fourier sums, then let the period grow at fixed $a$. The denominator stays positive, so the Riemann sums converge. Divide by the limiting variance.

$$
\begin{aligned}
M_{\rm chain}
 &= \frac{1}{2\pi}\int_{-\pi}^{\pi}2P(\theta)
       \frac{s^2\omega^2(\theta)}{2+s^2\omega^2(\theta)}\,d\theta\\
 &=\frac{2B\sinh x}{\sqrt{(1+B\cosh x)^2-B^2}}.
\end{aligned}
$$

For the second equality, cancellation leaves the average of $1/(c-B\cos\theta)$ with $c=1+B\cosh x>B$. Substituting $z=\tan(\theta/2)$ gives the integral of $2/[(c-B)+(c+B)z^2]$ on the real line. The exact average is $1/\sqrt{c^2-B^2}$.

## Limits

[Oscillator.lean](Oscillator.lean) takes the scalar expression above as its definition. It proves the rescalings and limits for any positive mesh tending to zero. The distributional and Fourier calculations are hand derivations.

| Setting | Limit |
|---|---|
| Isolated pair at $B=t/a$ | $M_{\rm pair}\to 2tm/(2+tm)$ |
| Full chain at $B=t/a$ | $M_{\rm chain}/\sqrt a\to m\sqrt{2t}$ |
| Full chain at $B=t/a^2$ | $M_{\rm chain}\to 2m/\sqrt{2/t+m^2}$ |

The short-clock upper bound has the right power of $a$ on this control. A positive gap can coexist with vanishing short-clock motion of the whole chain. On the longer clock positive motion is possible. This comparison concerns a soluble Gaussian model and leaves the Wilson lower bound open.

The [independent control](check.py) sums the original Fourier weights and compares with the closed form at 126 parameter choices. The page uses the stable denominator $1+2B\cosh x+(B\sinh x)^2$ under the square root.
