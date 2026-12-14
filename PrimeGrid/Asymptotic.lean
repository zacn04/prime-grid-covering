module
public import PrimeGrid.Interpolation

/-!
# Uniform logarithmic normalization

A pair of values f(q), f(r) approaches (c,c) uniformly over r ≥ q when
f tends to c. Apply continuity of division at this pair with c positive,
then continuity of multiplication at (1,1).
-/

@[expose] public section

open Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace PrimeGrid

variable {α : Type} [LinearOrder α]

/-- Eventual uniformity over all upper cutoffs. -/
def UniformTail (f : α → α → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∀ r ≥ q, |f q r - 1| < ε

theorem uniform_mul {f g : α → α → ℝ} (hf : UniformTail f) (hg : UniformTail g) :
    UniformTail (fun q r => f q r * g q r) := by
  intro ε he
  have hc : ContinuousAt (fun x : ℝ × ℝ => x.1 * x.2) (1, 1) :=
    continuousAt_fst.mul continuousAt_snd
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hc ε he
  filter_upwards [hf δ hd, hg δ hd] with q h₁ h₂ r hr
  have hx : dist (f q r, g q r) ((1, 1) : ℝ × ℝ) < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (h₁ r hr) (h₂ r hr)
  simpa only [Real.dist_eq, one_mul] using h hx

theorem uniform_ratio [Nonempty α] {f : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : Tendsto f atTop (𝓝 c)) :
    UniformTail (fun q r => f r / f q) := by
  intro ε he
  have hh : ContinuousAt (fun x : ℝ × ℝ => x.1 / x.2) (c, c) :=
    continuousAt_fst.div continuousAt_snd hc.ne'
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp hh ε he
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf δ hd
  filter_upwards [eventually_ge_atTop N] with q hq r hr
  have hx : dist (f r, f q) (c, c) < δ := by
    rw [Prod.dist_eq]
    exact max_lt (hN r (hq.trans hr)) (hN q hq)
  simpa only [Real.dist_eq, div_self hc.ne'] using h hx

theorem uniformNat_iff (f : ℕ → ℕ → ℝ) : UniformNat f ↔ UniformTail f := by
  constructor
  · intro h ε he
    obtain ⟨N, _, hN⟩ := h ε he
    exact eventually_atTop.2 ⟨N, fun q hq r hr => hN q r hq hr⟩
  · intro h ε he
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((h ε he).and (eventually_ge_atTop 2))
    exact ⟨N, (hN N le_rfl).2, fun q r hq hr => (hN q hq).1 r hr⟩

theorem VP_log_uniform : UniformTail (fun q r : ℕ => VP q r / (log q / log r)) := by
  obtain ⟨c, hc, h⟩ := mertens
  intro ε he
  filter_upwards [uniform_ratio hc h ε he, eventually_ge_atTop 2] with q hq h2 r hr
  rw [VP_ratio h2 hr]
  exact hq r hr

theorem log_of_product {w : Ω} (hw : UniformNat (fun q r => ratio q r w)) :
    UniformNat (fun q r => FP q r w / (log q / log r)) := by
  have h := uniform_mul ((uniformNat_iff _).mp hw) VP_log_uniform
  apply (uniformNat_iff _).mpr
  intro ε he
  filter_upwards [h ε he] with q hq r hr
  simpa only [ratio, div_mul_div_cancel₀ (VP_pos q r).ne'] using hq r hr

theorem log_asymptotic :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ q r : ℕ,
      N ≤ q → q ≤ r → |FP q r w / (log q / log r) - 1| < ε :=
  product_asymptotic.mono fun _ h => log_of_product h

end PrimeGrid
end
