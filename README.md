# Random prime-grid coverings in Lean 4

[Read the draft (PDF)](paper/prime_covering_draft.pdf)

For each fixed real $c>0$, the project proves the uniform first-moment estimate and both almost-sure uniform asymptotics for deletions of radius $c/p$. Natural and real cutoffs use one product law. The original half-radius second-moment results are included.

## Completion

| Radius or input | Maximal bound | Almost-sure product and logarithmic limits | Cutoffs |
|---|---|---|---|
| $c=1/2$ | Proved, second moment $O(1/(Q\log Q))$ and G1 | Proved | Natural and real |
| Positive integral $2c$, including $c=1$ | G1 proved with a component-independent drift estimate | G2 and G3 proved | Natural and real |
| $0<c<1/2$ | G1 proved, with $k=0$ | G2 and G3 proved | Natural and real |
| Nonintegral $2c>1$ | G1 proved using the surviving-label estimate | G2 and G3 proved | Natural and real |
| Arbitrary fixed $c>0$ | G1 proved, $O_c(1/\log Q)$ | G2 and G3 on one event for this $c$ | Natural and real |
| Arithmetic assumptions | All discharged, including generalized Mertens and the two series bounds | No conditional results needed | |

No mathematical correction to the three targets was needed. The probability-one event can depend on $c$. Fixed-cutoff positivity and square-tail packing are outside these statements.

## Theorem map

Import [PrimeGrid](PrimeGrid.lean). The new results below are in `PrimeGrid.General`. Each final theorem takes `(c : ℝ) (hc : 0 < c)`. The constants and thresholds are proved to exist. The prime law has no external hypotheses.

| Target | Natural cutoffs | Real cutoffs |
|---|---|---|
| G1, expectation of the nonnegative extended supremum | [prime_maximal](PrimeGrid/General/Infinite.lean) | [real_maximal](PrimeGrid/General/RealCutoffs.lean) |
| G2, one lower threshold for all upper cutoffs | [product_asymptotic](PrimeGrid/General/Asymptotic.lean) | [real_product_asymptotic](PrimeGrid/General/RealCutoffs.lean) |
| G3, denominator $(\log Q/\log R)^{2c}$ | [log_asymptotic](PrimeGrid/General/Asymptotic.lean) | [real_log_asymptotic](PrimeGrid/General/RealCutoffs.lean) |

[`joint_limits` and `joint_asymptotics`](PrimeGrid/General/RealCutoffs.lean) give all four limits on one event, respectively as literal extended suprema converging to zero and in epsilon form. [`auxiliary_maximal`](PrimeGrid/General/Bounds.lean) includes the absolute drift series, martingale square maximum and ratio maximum. The [proof guide](GENERAL.md) maps the supporting lemmas.

[`PrimeGrid.Ω` and `PrimeGrid.μ`](PrimeGrid/PrimeModel.lean) are the dependent product of `Fin p` over primes and the product of its uniform laws. [`cell`](PrimeGrid/General/Cells.lean) clips the closed interval to $[0,1]$. [`UP` and `FP`](PrimeGrid/General/PrimeModel.lean) use the actual survivor set and its Lebesgue measure. [`V s Q R`](PrimeGrid/General/Product.lean) uses the exponent parameter **$s=2c$**. The real counterpart `realV c Q R` takes **$c$**. The lower cutoff is excluded and the upper cutoff included. G1 provides $Q_c>2c$.

The original namespace `PrimeGrid` retains [`finite_maximal_pi` and `empty_horizon`](PrimeGrid/Laws.lean), [`mertens`](PrimeGrid/Mertens.lean), [`prime_maximal`](PrimeGrid/Infinite.lean), [`real_maximal` and `joint_asymptotics`](PrimeGrid/RealCutoffs.lean). The finite theorem needs only strictly increasing natural denominators at least two, with any length including zero. See [the half-radius guide](PROOF.md).

## Reproduce and audit

[Lean 4.35.0](lean-toolchain) and [the manifest](lake-manifest.json) pin mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its transitive dependencies. There are no new library dependencies. In a fresh source directory with Elan installed, `lake exe cache get` can populate the mathlib cache first. Keep the manifest in place. The recorded clean build used the existing [nine pinned clean checkouts](verification/pins.txt) with no project build directory.

```sh
lake build
lake env lean verification/Audit.lean
python3 verification/check.py
lake env lean verification/Boundary.lean
lake env lean verification/GeneralBoundary.lean
lake env lean verification/Specification.lean
lake env lean verification/Closure.lean
lake env leanchecker --fresh --verbose PrimeGrid
```

- [Clean build](verification/build.txt) completed 3,281 jobs.
- [Audit source](verification/Audit.lean) prints definitions, shows 116 selected signatures and runs `#print axioms` for all 692 named public declarations. [Exact output](verification/audit.txt) and [allowlist check](verification/check.txt) show that each final theorem uses only `propext`, `Classical.choice` and `Quot.sound`.
- [Closure check](verification/Closure.lean) independently traverses the types and proof terms of 1,077 project constants from 42 modules, including private and generated declarations. It reaches 49,504 declarations. It checks the axiom allowlist and verifies specific dependency paths for [36 roots](verification/closure.txt). [Fresh kernel replay](verification/replay.txt) of the root with its imported dependencies exited with status 0. The check script also compares all [253 original signatures](verification/half-api.txt) against the pre-extension build.
- [Specification](verification/Specification.lean) separately spells out the uniform product law, geometry, windows and targets. The main theorems type-check directly against it. The [half-radius](verification/Boundary.lean) and [general-radius](verification/GeneralBoundary.lean) examples check clipping, endpoints, empty windows and a drift sign change.
