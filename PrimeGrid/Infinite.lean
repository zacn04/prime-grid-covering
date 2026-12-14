module
public import PrimeGrid.PrimeModel
public import PrimeGrid.Maximal

/-!
# Removing the upper cutoff

The finite maximum on [q, q+t] is bounded by a pullback of the finite product
maximum. All suprema here are nonnegative extended reals. Monotone convergence
then removes t. Almost-everywhere finiteness precedes any real integral.
-/

@[expose] public section

open MeasureTheory Filter Real
open scoped ENNReal Topology
noncomputable section
namespace PrimeGrid

def ratio (q r : ℕ) (w : Ω) := FP q r w / VP q r

def loss (q r : ℕ) (w : Ω) : ℝ≥0∞ := ENNReal.ofReal (|ratio q r w - 1| ^ 2)

def supLoss (q : ℕ) (w : Ω) : ℝ≥0∞ := ⨆ r : ℕ, ⨆ (_ : q ≤ r), loss q r w

def partialLoss (q t : ℕ) (w : Ω) : ℝ≥0∞ :=
  ⨆ r : ℕ, ⨆ (_ : q ≤ r), ⨆ (_ : r ≤ q + t), loss q r w

theorem measurable_loss (q r : ℕ) : Measurable (loss q r) := by
  have := FP_meas q r
  unfold loss ratio
  simp only [sq_abs]
  fun_prop

theorem measurable_supLoss (q : ℕ) : Measurable (supLoss q) :=
  Measurable.iSup fun r => Measurable.iSup fun _ => measurable_loss q r

theorem measurable_partial (q t : ℕ) : Measurable (partialLoss q t) :=
  Measurable.iSup fun r => Measurable.iSup fun _ =>
    Measurable.iSup fun _ => measurable_loss q r

theorem partial_mono (q : ℕ) : Monotone (partialLoss q) := by
  intro t u h w
  exact iSup_mono fun r => iSup_mono fun _ => iSup_le fun hr =>
    le_iSup_of_le (hr.trans (Nat.add_le_add_left h q)) le_rfl

theorem partial_sup (q : ℕ) (w : Ω) : supLoss q w = ⨆ t, partialLoss q t w := by
  apply le_antisymm
  · exact iSup_le fun r => iSup_le fun h => le_iSup_of_le r <|
      le_iSup_of_le r <| le_iSup_of_le h <| le_iSup_of_le (Nat.le_add_left r q) le_rfl
  · exact iSup_le fun t => iSup_mono fun r => iSup_mono fun _ => iSup_le fun _ => le_rfl

theorem maxErr_nn {n : ℕ} (d : Fin n → ℕ) (w : Sample d) : 0 ≤ maxErr d w :=
  (sq_nonneg _).trans (le_peak (fun j => err d j w) (le_refl n))

theorem partial_le (q t : ℕ) (w : Ω) : partialLoss q t w ≤
    ENNReal.ofReal (maxErr (enum q (q + t)) (project q (q + t) w)) := by
  refine iSup_le fun r => iSup_le fun _ => iSup_le fun hr => ?_
  obtain ⟨j, hj, he⟩ := prefix_exists q hr
  apply ENNReal.ofReal_le_ofReal
  rw [ratio, ← F_prefix he, ← V_prefix he]
  exact le_peak (fun k => err (enum q (q + t)) k (project q (q + t) w)) hj

theorem partial_expect (q t : ℕ) :
    (∫⁻ w, partialLoss q t w ∂μ) ≤
      ENNReal.ofReal (8 * (1 + bP q (q + t)) * AP q (q + t) + 2 * bP q (q + t) ^ 2) := by
  let d := enum q (q + t)
  have hd : ∀ i, 2 ≤ d i := enum_ge
  have := sample_nonempty hd
  refine (lintegral_mono (partial_le q t)).trans ?_
  rw [← lintegral_map (f := fun v => ENNReal.ofReal (maxErr d v))
    Measurable.of_discrete (project_meas q (q + t)), project_law,
    ← ofReal_integral_eq_lintegral_ofReal maxErr_integrable
      (ae_of_all _ (maxErr_nn d))]
  rw [← b_project, ← A_project]
  exact ENNReal.ofReal_le_ofReal (finite_maximal hd d.strictMono)

/-- Target A in eventual form. -/
theorem maximal_eventually : ∀ᶠ q : ℕ in atTop,
    (∫⁻ w, supLoss q w ∂μ) ≤ ENNReal.ofReal (C / scale q) := by
  filter_upwards [rhs_bound] with q hq
  simp_rw [partial_sup]
  rw [lintegral_iSup (measurable_partial q) (partial_mono q)]
  exact iSup_le fun t => (partial_expect q t).trans
    (ENNReal.ofReal_le_ofReal (hq _ (Nat.le_add_right q t)))

theorem prime_maximal : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ q ≥ N,
    (∫⁻ w, ⨆ r : ℕ, ⨆ (_ : q ≤ r), ENNReal.ofReal (|FP q r w / VP q r - 1| ^ 2) ∂μ)
      ≤ ENNReal.ofReal (c / ((q : ℝ) * log q)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (maximal_eventually.and (eventually_ge_atTop 2))
  exact ⟨C, C_pos, N, (hN N le_rfl).2, fun q hq => (hN q hq).1⟩

theorem maximal_finite : ∀ᶠ q : ℕ in atTop,
    (∀ᵐ w ∂μ, supLoss q w < ∞) ∧ Integrable (fun w => (supLoss q w).toReal) μ := by
  filter_upwards [maximal_eventually] with q hq
  have hf := (lt_of_le_of_lt hq ENNReal.ofReal_lt_top).ne
  exact ⟨ae_lt_top (measurable_supLoss q) hf,
    integrable_toReal_of_lintegral_ne_top (measurable_supLoss q).aemeasurable hf⟩

end PrimeGrid
end
