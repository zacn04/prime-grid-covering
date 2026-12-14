# Proof guide for arbitrary positive radii

All names in this guide are in `PrimeGrid.General` unless qualified otherwise. The estimates use $\kappa=2c$, $k=\lfloor\kappa\rfloor$ and $\beta=\kappa-k$. The estimates on prime products take the multiplier $s$ as argument, so $V^c_{Q,R}$ is `V (2*c) Q R` and $W_p$ is `V (k c) Q (p-1)`. The product in a normalized increment includes the current prime.

## Geometry and drift

1. [Lattice](PrimeGrid/General/Lattice.lean) gives exact integer sets for closed and strict coverage in `mem_lattice` and `mem_openLattice`. The count `g` is measurable, periodic, nonnegative and bounded by $2c+1$. The pointwise dichotomy `g_values` allows the extra value on the exceptional lattice even for integral $2c$. The identity
   $$
   g_c(y)-2c=\{y-c\}-\{y+c\}
   $$
   holds off a countable set by `h_ae`. Periodicity proves `g_mean`. Splitting off an integral number of periods gives `periodic_discrepancy` with bound `osc c / p`. Here `osc` is zero for integral $2c$ and one otherwise. For $\beta>0$, `open_card` gives at least $k$ strict hits at **every** point.
2. [Cells](PrimeGrid/General/Cells.lean) defines `cell`, `hit`, `choices`, `strictChoices` and the actual count `actual`. The lemmas `actual_eq`, `strict_count`, `off_strips`, `strips_bound` and `actual_difference` handle restriction to allowed digits. The strips have combined measure at most $2c/p$. For any measurable $U\subseteq[0,1]$, `actual_int` proves integrability, `sum_hit` integrates the finite sum of indicators, and `strip_error` bounds the error by $e_c/p$, with $e_c=2c(2c+1)$.
3. [Pieces](PrimeGrid/General/Pieces.lean) treats open, closed and half-open intervals through the inclusions $(a,b)\subseteq S\subseteq[a,b]$, including degeneracies. `Piece.error` uses equality almost everywhere with $(a,b]$. `components` is the least number in a finite exact disjoint decomposition. [Topology](PrimeGrid/General/Topology.lean) proves `components_eq`, identifying it with the cardinality of `connectedComponentIn U '' U` whenever such a decomposition exists. In particular `component_discrepancy` bounds the integral error by $(e_c + m\,\mathrm{osc}(c))/p$. [Geometry](PrimeGrid/General/Geometry.lean) proves `integer_discrepancy` for every measurable subset of the unit interval, even with infinitely many components.
4. [Boundary](PrimeGrid/General/Boundary.lean) distinguishes a deleted endpoint from a survivor. A point of `Exposed` is strictly interior to $[0,1]$ and satisfies $|d_i x-a_i|\ge c$ for **every** processed label. For the source itself this holds with equality by `endpoint_abs`. Interior frontier points of the deleted union must be such labels by `interior_hit` and `exposed_boundary`. On a gap between these cuts, preconnectedness forces the surviving part either to be empty or to contain the whole open gap. `partition_bound` cuts only at deleted points. `component_bound` counts at most one plus the two filtered label counts. Coincident labels only increase that bound. [Labels](PrimeGrid/General/Labels.lean) gives the direct topological statements `exposed_iff` and `prime_frontier`. Every interior point of the survivor frontier is deleted, is a labelled endpoint and belongs to none of the deletion interiors. `true_count` and `topological_bound` apply it to the prime survivor.

## Why the expected component count is small

[Exposure](PrimeGrid/General/Exposure.lean) and [Components](PrimeGrid/General/Components.lean) prove the estimate on an arbitrary sorted projection of a prime window. The estimate also holds for any injective rearrangement of its indices. For a fixed interior point put $d=\min(x,1-x)$ and $H=\max(Q,(c+2)/d)$. The proof proceeds as follows.

- `survive_mean` uses the original independent resampling identity to factor avoidance over a finite set of coordinates. `avoid_eq` counts strict hits exactly. `avoid_le` retains the factors for $r>H$.
- `flag_update` fixes the source digit by resampling. `remaining_product` erases its single index from the entire processed set. Every remaining index, including all earlier ones, participates. A missing factor costs at most two because $1-k/r\ge1/2$.
- `cutoff_product` compares the retained product to $V(k,Q,R)$. If $\lfloor H\rfloor\ge R$, the retained product is one and monotonicity gives $V(k,Q,\lfloor H\rfloor)\le V(k,Q,R)$. The resulting `exposed_conditional` bound is $4V(k,Q,R)(\log H/\log Q)^k$. `price` is zero on exterior and clipped labels. In [Labels](PrimeGrid/General/Labels.lean), `fixed_mass` proves the conditioning event has mass $1/q$ for source denominator $q$. The lemmas `fixed_conditional` and `exposure_probability` give the same result with mathlib’s conditional probability measure.
- [Grid](PrimeGrid/General/Grid.lean) proves the uniform grid average by telescoping. For either shift $t=\pm c$, a positive translate $u=a+t$ is at least $\eta_t=\lfloor-t\rfloor+1+t>0$. Thus
  $$
  1/\sqrt u \le (1+\sqrt{1+1/\eta_t})(\sqrt{u+1}-\sqrt u).
  $$
  The estimate for the opposite edge uses the reversed grid and shift $1-t$. The exponential series inequality gives $(\log z)^k\le 2^k k!\sqrt z$ for $z\ge1$, so `price_le` reduces the desired sum to the two square-root sums. `grid_average` includes the closest points in the same bound. `beta_not_int`, `intDist_pos` and `endpoint_separation` also give the requested distance-to-integers statement.
- `marks_mean` sums the conditional bounds. `prime_expected_components` and `expected_topological_count` give $1+\mathrm{labels}(c)\pi(R)V(k,Q,R)$ at $R=p-1$. For $k=0$ the weight is one and `component_crude` is sufficient. The integer branch of `expected_drift` uses `drift_integer`.

## Arithmetic

[Product](PrimeGrid/General/Product.lean) proves `log_relative_error` with constant $2s^2+2s$ over $p^2$ for $s\ge0$, $2s\le p$ and $p\ge2$. `mertens_uniform` combines the summable correction with `PrimeGrid.VP_log_uniform` from the existing Mertens proof. `comparison` gives uniform factors $1/2$ and $2$. [Arithmetic](PrimeGrid/General/Arithmetic.lean) proves `ratio_comparison` with factors $1/4$ and $8$ around $(\log p/\log Q)^\beta$, taking account of the extra factor at $p$.

[Square](PrimeGrid/General/Square.lean) splits the tail at $2Q$. The product over this block is eventually at least $2/3$ by `doubling`. The first block costs at most $3\log4/(Q\log Q)$, and passing to $2Q$ multiplies the remaining bound by at most $3/4$. This gives `square_bound` and `square_series` with constant $12\log4$.

[Slow](PrimeGrid/General/Slow.lean) implements discrete partial summation. For $b<1$ and $x,y>0$, `power_difference` proves
$$
(y-x)y^{b-2}\le \frac{x^{b-1}-y^{b-1}}{1-b}.
$$
Write $S(n)=\sum_{p\le n}-\log(1-1/p)\log p$ and $E(n)=S(n)-\log n$. The previously checked `PrimeGrid.first_mertens` gives $|E(n)|\le B$. The nonnegative quantity
$$
\frac{(\log n)^{b-1}}{1-b} + (B-E(n))(\log n)^{b-2}
$$
decreases by at least the required summand at each prime step. This yields `slow_tail`, `slow_bound` and `slow_series` with normalized constant $1/(1-b)+2B$. `prime_series` proves summability from uniform finite-subsum bounds.

`count_eventually` uses `Chebyshev.eventually_primeCounting_le`. `envelope_point` reduces the normalized one-step bound to the square and slow series with $b=\beta$. The results are `drift_sum_bound` and `drift_series`. `good` proves that all inequalities in the internal range predicate `Good` hold eventually.

## Probability and uniformity

[Model](PrimeGrid/General/Model.lean) uses the existing finite law `PrimeGrid.law` with the same initial-segment filtration. `F_step` deletes the actual intersection, `condExp_hit` and `condExp_F` compute the conditional means, and `delta_meas` and `D_predictable` establish predictability. [Martingale](PrimeGrid/General/Martingale.lean) proves `condExp_variance` with bound $e_c F_-/p^2$, `martingale`, `square_integrable`, `expect_F`, `increment_variance` and `second_step`. The latter cancels the cross term. The shared [`PrimeGrid.doob_L2_of_test`](PrimeGrid/Maximal.lean) proves the strong inequality with factor four by the half-radius potential argument.

[Finite](PrimeGrid/General/Finite.lean) identifies the prime prefix before a step in `before` and the updated product in `v_prefix`. `variation_bound`, `expect_F_le` and `finite_second` yield `finite_doob`. `mean_square` applies finite Cauchy–Schwarz before the monotone limit. This gives `finite_maximal` with $C_c=\sqrt{\mathrm{varianceConst}(c)}+\mathrm{driftConst}(c)$.

[PrimeModel](PrimeGrid/General/PrimeModel.lean) proves exact prefix identities and transfers integrals by `PrimeGrid.project_law`. [History](PrimeGrid/General/History.lean) builds the filtration of the primes in $(Q,R]$, proves `prime_martingale` with `MP_empty` as its initial condition, and proves `project_avg`. [Conditional](PrimeGrid/General/Conditional.lean) transports the conditional hit, mean and centered second moment to the common space in mathlib notation.

[Infinite](PrimeGrid/General/Infinite.lean) uses `window_transfer` and `MeasureTheory.lintegral_iSup` for all three nonnegative maxima. `Dstar_series` identifies the increasing variation supremum with the series. `maximal_finite` establishes almost-everywhere finiteness and integrability. [Bounds](PrimeGrid/General/Bounds.lean) collects eventual estimates without any external arithmetic parameters.

[Asymptotic](PrimeGrid/General/Asymptotic.lean) proves `markov` and `failure_series` along $a_m=2^{m^2}$, then `subsequence_ae` on the countable intersection over positive rational tolerances. `block_tendsto` uses $\log a_m/\log a_{m+1}\to1$. For $a\le Q\le b$, `sandwich` proves
$$
T(a,R)V(2c,a,b)\le T(Q,R)\le T(b,R)/V(2c,a,b)
$$
where $T=F/V$. The empty upper window gives $T(b,R)=1$ for $R<b$. `interpolate` handles all cutoffs, and `log_of_product` uses uniform relative Mertens. [RealCutoffs](PrimeGrid/General/RealCutoffs.lean) proves the exact floor identities, including `floor_sup`. Applying `uniform_power` to `PrimeGrid.log_floor_uniform` handles the logarithms. G1 for real cutoffs uses $2C_c$.

## Verification notes

The two changes to existing proof modules expose the finite centering bound in `Averaging` and share the strong Doob proof in `Maximal`. The [baseline build](verification/half-build.txt) preceded the extension. [HalfAPI](verification/HalfAPI.lean) checks the 253 public names from that build. All 253 printed signatures match the [baseline](verification/half-api.txt) byte for byte. The original axiom reports are unchanged. The clean build and checks are listed in [README](README.md). The tests at $c=5/4$ verify that with the digit at 5 fixed at zero and lower cutoff 3, the digit at 7 changes the drift at 11 from $1/88$ to $-1/847$. The argument uses absolute normalized drift throughout. No counterexample to the stated targets or mathematical repair was found.
