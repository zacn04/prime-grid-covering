module
public import PrimeGrid.General.Geometry
public import PrimeGrid.General.RealCutoffs

/-!
# Unconditional auxiliary maximal estimates and integrability
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

/-- The same good range works for the total absolute drift, the martingale square
maximum, and the absolute ratio error. This statement expands the series and both
suprema. The constants are given explicitly by the definitions in the proof. -/
theorem auxiliary_maximal (c : ℝ) (hc : 0 < c) :
    0 < driftConst c ∧ 0 < varianceConst c ∧ 0 < C c ∧
    ∀ᶠ q : ℕ in atTop, 2 ≤ q ∧ 2*c < q ∧
      (∀ r : ℕ, 0 < V (2*c) q r) ∧
      (∫⁻ w, ∑' p, absDrift c q w p ∂μ) ≤ ENNReal.ofReal (driftConst c / log q) ∧
      (∫⁻ w, ⨆ r : ℕ, ⨆ (_ : q ≤ r), ENNReal.ofReal |MP c q r w - 1|^2 ∂μ)
        ≤ ENNReal.ofReal (varianceConst c / (q * log q)) ∧
      (∫⁻ w, ⨆ r : ℕ, ⨆ (_ : q ≤ r), ENNReal.ofReal |ratio c q r w - 1| ∂μ)
        ≤ ENNReal.ofReal (C c / log q) := by
  refine ⟨driftConst_pos hc,varianceConst_pos hc,C_pos hc,?_⟩
  filter_upwards [good hc] with q h
  refine ⟨h.1.1,by linarith [h.2.1],V_pos h.large,?_,?_,maximal_bound hc h⟩
  · simp_rw [← Dstar_series h.large]
    exact Dstar_bound hc h
  · simp_rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    exact martingale_maximal hc h


theorem prime_memLp {c : ℝ} (q r : ℕ) : MemLp (MP c q r) 2 μ :=
  (memLp_two_iff_integrable_sq (MP_meas c q r).aestronglyMeasurable).mpr
    (MP_square_integrable c q r)

theorem total_drift_ae (c : ℝ) (hc : 0 < c) :
    ∀ᶠ q : ℕ in atTop, ∀ᵐ w ∂μ, (∑' p, absDrift c q w p) < ∞ := by
  filter_upwards [good hc] with q h
  simp_rw [← Dstar_series h.large]
  exact (maximal_finite hc h).1.1

theorem real_maximal_finite (c : ℝ) (hc : 0 < c) :
    ∀ᶠ q : ℝ in atTop, (∀ᵐ w ∂μ, realSupLoss c q w < ∞) ∧
      Integrable (fun w => (realSupLoss c q w).toReal) μ := by
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_nat_floor_atTop (α:=ℝ)).eventually (good hc)] with q hq h
  rw [floor_sup c hq]
  exact (maximal_finite hc h).2.2

end PrimeGrid.General
end
