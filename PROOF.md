# Proof guide

The scope is the random half-radius interval model in the question motivated by [Hauke and Kowalski, Remark 4.1](https://arxiv.org/abs/2502.08335). The formalization uses no result from that paper. All references below are to the pinned Lean project or its mathlib dependency.

## Geometry and conditional moments

[Cells](PrimeGrid/Cells.lean) keeps both endpoints closed and intersects with $[0,1]$. Write

$$
G(k)=\lambda\bigl(U\cap(-\infty,(k-1/2)/d]\bigr).
$$

The difference $G(k+1)-G(k)$ measures the half-open cell inside $U$. The lemma `Ioc_ae_eq_Icc` removes the endpoint discrepancy even after intersection with $U$. Every set whose mass is subtracted lies in $[0,1]$. The lemmas **finite_unit**, **U_finite**, **UP_finite**, and **realU_finite** deal with finiteness for the underlying Lebesgue measure.

The right endpoint from an earlier denominator $q$ is at most $1-1/(2q)$, strictly below $1-1/(2d)$. Thus $G(0)=0$ and $G(d)=F-1/(2d)$. Telescoping gives **sum_hit**. In particular the missing terminal half-cell contributes a positive drift.

[Averaging](PrimeGrid/Averaging.lean) exchanges the digit at index $i$ with an independent fresh uniform digit. This bijection preserves the finite average. Testing against indicators of events known at time $i$ proves **condExp_eq_avg** in [Laws](PrimeGrid/Laws.lean) for functions of the first $i+1$ coordinates. The new mass is exactly the old mass minus the hit. Its conditional mean and centered second moment satisfy

$$
\mathbb E_i F_{i+1}=(1-1/d_i)F_i+\frac1{2d_i^2},
\qquad
\mathbb E_i[(F_{i+1}-\mathbb E_i F_{i+1})^2]\le F_i/d_i^2 .
$$

These are **condExp_F** and **condExp_variance**. The variance estimate follows from $0\le Z\le1/d_i$ and $Z^2\le Z/d_i$.

**martingale** uses mathlib's set-integral criterion. **M_memLp** proves square integrability. The drift correction in $M_j=F_j/V_j-b_j$ yields **integral_F**. [Variance](PrimeGrid/Variance.lean) and [Moments](PrimeGrid/Moments.lean) prove orthogonality and the chain

$$
\mathbb E|M_n-1|^2
\le \sum_{i<n}\frac{\mathbb E F_i}{d_i^2 V_{i+1}^2}
= \sum_{i<n}\frac{1+b_i}{d_i(d_i-1)V_{i+1}}
\le (1+b_n)A_n.
$$

## The strong maximal bound

In the pinned [OptionalStopping.lean](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Probability/Martingale/OptionalStopping.lean), **MeasureTheory.maximal_ineq** bounds a threshold times a crossing probability by a restricted terminal integral. [Maximal](PrimeGrid/Maximal.lean) proves the strong estimate directly. No MathFin dependency is needed.

Let $x=M_j-1$, $z=M_{j+1}-1$, and $y=\max_{k\le j}|M_k-1|$. For $H(y,x)=y^2-2y|x|$,

$$
H(\max(y,|z|),z)\le H(y,z)\le H(y,x)-2y\,s(x)(z-x),
$$

where $s(x)=1$ for $x\ge0$ and $-1$ otherwise. The first inequality follows by completing the square in $y$. The second uses $|z|\ge s(x)z$. The multiplier is predictable, so the expected potential never increases from zero. Since $y^2\le 2H(y,x)+4x^2$, **doob_L2** follows. Finally $0\le b_j\le b_n$ gives the requested constants 8 and 2. The finite integral is justified by **maxErr_integrable**.

## Arithmetic without an assumed Mertens theorem

[Chebyshev](PrimeGrid/Chebyshev.lean) uses **Chebyshev.theta_le_log4_mul_x** and **Chebyshev.theta_eq_sum_primesLE_log**. Put

$$
W(n)=\sum_{p\le n}\frac{\log p}{p(p-1)},\qquad
H(n)=W(n)-\frac{\vartheta(n)}{n(n+1)}+\frac{2\log 4}{n}.
$$

For $n\ge1$, $H(n)\ge W(n)$ and $H(n+1)\le H(n)$. Hence $W(r)-W(q)\le2\log(4)/q$ for $1\le q\le r$.

Write $S(n)=\sum_{p\le n}[-\log(1-1/p)]\log p$ and $E(n)=S(n)-\log n$. The pinned **Nat.factorization_factorial** and **Nat.factorization_factorial_le_div_pred** give $n/p-1\le v_p(n!)\le n/(p-1)$. The elementary logarithm inequalities give $1/p\le-\log(1-1/p)\le1/(p-1)$. It follows that

$$
|nS(n)-\log(n!)|\le\vartheta(n)+nW(n)\le3n\log4 .
$$

The pinned **Real.le_sum_log_nat**, **Real.sum_log_le'**, and **Real.sum_log_eq_log_factorial** give $|E(n)|\le B=3\log4+1$.

[Mertens](PrimeGrid/Mertens.lean) corrects the boundary term by setting

$$
Z(n)=\log P(n)+\log\log n+\frac{E(n)}{\log n}.
$$

With $x=\log n$ and $y=\log(n+1)$, the jump in $S$ cancels the jump in $\log P$. For $n\ge2$,

$$
Z(n+1)-Z(n)=-E(n)(1/x-1/y)+\log y-\log x-(y-x)/y .
$$

The last three terms together lie in $[0,1/x-1/y]$ since $0\le y-x\le1$. Thus the absolute increments telescope against $(B+1)(1/x-1/y)$. The Cauchy limit exists, the correction vanishes, and exponentiation yields **mertens** with a strictly positive limit. Its numerical value is immaterial.

In [Estimates](PrimeGrid/Estimates.lean), $L(n)=P(n)\log n$ eventually satisfies $L(q)\le4L(p)$ for every $p\ge q$. This gives

$$
b_{q,r}\le A_{q,r}/2,\qquad
A_{q,r}\le \frac4{\log q}\bigl(W(r)-W(q)\bigr)
\le\frac{8\log4}{q\log q}.
$$

Once $A_{q,r}\le1$, **rhs_bound** gives $C=144\log4$ for integer cutoffs. The threshold is existential.

## One sequence and one event

[PrimeModel](PrimeGrid/PrimeModel.lean) uses **Measure.infinitePi**. Uniformity and mutual independence are **uniform_digit** and **independent_digits**. The injective projection theorem uses **Measure.map_infinitePi_infinitePi_of_inj** and **Measure.infinitePi_eq_pi**. Sorting a finite window identifies every earlier window with a prefix, including the empty prefix. **U_prefix** is set equality. **A_project** and **b_project** use exactly the prefix ending at each prime.

[Infinite](PrimeGrid/Infinite.lean) bounds the maximum through $q+t$ using the finite theorem and the projection law. Monotone convergence via **lintegral_iSup** proves A in extended nonnegative reals. **maximal_finite** gives almost-everywhere finiteness and integrability of the real conversion for every sufficiently large integer cutoff.

[Dyadic](PrimeGrid/Dyadic.lean) uses **meas_ge_le_lintegral_div** and **ae_eventually_notMem**. A geometric majorant suffices for the summable tail. The countable intersection over positive rational tolerances produces one event for all real tolerances.

[Interpolation](PrimeGrid/Interpolation.lean) writes $T(q,r)=F_{q,r}/V_{q,r}$. For $a\le q\le b$ and $q\le r$, **sandwich** gives

$$
T(a,r)V_{a,b}\le T(q,r)\le T(b,r)/V_{a,b}.
$$

For $r<b$ the upper window is empty, so $T(b,r)=1$ and $V_{a,b}\le V_{q,r}$. For $r\ge b$ the product identity gives $V_{a,b}V_{b,r}=V_{a,r}\le V_{q,r}$. This handles both cases without a separate short-window union bound. For consecutive dyadic endpoints the block product tends to 1.

[Asymptotic](PrimeGrid/Asymptotic.lean) obtains C by uniform convergence of $L(r)/L(q)$ for $r\ge q$. [RealCutoffs](PrimeGrid/RealCutoffs.lean) proves exact floor identities and uses $1\le\log x/\log\lfloor x\rfloor\le1+\log2/\log\lfloor x\rfloor$ for $x\ge2$. The real supremum equals the natural supremum at the floored lower cutoff. The comparison $x\log x\le4\lfloor x\rfloor\log\lfloor x\rfloor$ gives the real maximal estimate with constant $4C$.
