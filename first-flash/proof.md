# A complete magnitude sweep and one missing sign

[Experiment](https://grativy6.github.io/peer-review/first-flash/explore.html) · [Paper review](report.md) · [Lean and Python replay](VERIFY.md)

## The model

The input is a rectangular pulse of unit height lasting one or two intervals of length $T>0$. The output is the sum of copies at delays $0,T,2T$ with fixed real weights $a,b,c\ge0$ of positive sum $D$. There is no memory before the pulse. The ideal latch observes the entire response and fires at or above $D/2$. Time intervals are half-open. The example uses weights in sixths, with the same scaling applied to the threshold.

One interval gives the successive levels $a,b,c$. Two intervals give $a,a+b,b+c,c$. Since the two middle levels sum to $D+b$, at least one reaches threshold. For one interval, capture means $\max(a,b,c)\ge D/2$.

## Why magnitudes lose the answer

Write $G(z)=a+bz+cz^2$ with $z=e^{-i\theta}$. The two example numerators factor as

$$
1+4z+4z^2=(1+2z)^2,\qquad
2+5z+2z^2=(1+2z)(2+z).
$$

For $|z|=1$, $|1+2z|^2=|2+z|^2=5+4\cos\theta$. The amplitudes therefore agree everywhere. This is an instance of the classical convolution ambiguity in [Beinert and Plonka, Theorem 2.3](https://num.math.uni-goettingen.de/plonka/pdfs/Beinert_Plonka.pdf#page=6). Our question concerns the threshold decision within this ambiguity.

In actual normalized units $G(1)/6=1.5$ for both examples. If $T=100$ ns then 10 MHz has $\theta=2\pi$. At that frequency both phase and gain agree. The alternating input at 5 MHz has $\theta=\pi$. Its signed gains are $+1/6$ and $-1/6$. Source polarity, sample timing and a common delay reference are essential. An unknown extra delay of $T$ alone would reverse this sign.

## Exact classification

Keep the three magnitude readings at phase increments $0,\pi,\pi/2$. In a common scale put

$$
D=a+b+c,\qquad u=a-b+c,\qquad q=(a-c)^2+b^2,\qquad
L=(D-|u|)/2,\qquad H=(D+|u|)/2.
$$

The third reading squared is $q$. The first two give the unordered pair $\{b,a+c\}=\{L,H\}$. Removing the central unit phase and writing $x=\cos\theta$ gives

$$
|G(z)|^2=(b+(a+c)x)^2+(a-c)^2(1-x^2)
=q+2LHx+(L^2+H^2-q)x^2.
$$

These three samples determine the entire magnitude curve in this class. For a possible middle weight $b=B$ and end sum $a+c=S$, the end weights must be

$$
a,c=\frac{S\pm\sqrt{q-B^2}}2.
$$

Both are nonnegative precisely when $B^2\le q\le B^2+S^2$. Swapping them leaves the peak unchanged.

* If $b=H$, the middle weight reaches threshold.
* If $b=L<H$, one of the ends must reach threshold for the path to fire. This is equivalent to $|a-c|\ge L$, hence $q\ge2L^2$.
* If $L=H$, the middle weight is exactly at threshold.

It follows that **two paths with this same magnitude record can disagree about capture exactly when**

$$
\boxed{L<H \quad\text{and}\quad H^2\le q<2L^2.}
$$

Indeed a miss demands the low middle weight and $q<2L^2$. A hit for the same data must use the high middle weight, requiring $q\ge H^2$. In that interval the square-root formulas construct both choices. This also proves why the left endpoint is included and the right endpoint is excluded.

One bit resolves every ambiguous case. Keep whether $u\le0$. The full decision is

$$
\text{capture}\iff (u\le0)\ \text{or}\ (q\ge2L^2).
$$

For $L=4,H=5,q=25$ in the displayed units, the three possible triples are $(1,4,4),(4,4,1),(2,5,2)$. Only the third reaches 4.5. At $q=32$ the smaller-middle family just touches 4.5 and both families fire. At $q=41$ an end weight is allowed to vanish.

[FirstFlash.lean](FirstFlash.lean) proves the algebraic identity, the two-interval test and the signed rule. [Boundary.lean](Boundary.lean) proves the real classification, realizes both branches, checks the three triples and rules out every deterministic reader of the magnitude-squared curve on this example.

## What the theorem leaves open

A known three-term response, common timing reference, nonnegative coefficients, ideal pulses and an inclusive threshold are substantive restrictions. The result addresses whether a **specified input** would register. It does not identify the cause of an empty record. Unknown delays, a longer impulse response, nonlinear clipping, sampling windows or a finite qualification time can all require more evidence.
