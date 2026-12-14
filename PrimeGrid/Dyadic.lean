module
public import PrimeGrid.Infinite
public import Mathlib.Probability.BorelCantelli
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# One event for every tolerance

Markov's inequality and a geometric majorant give summable failure probabilities
after discarding a finite prefix. The first Borel–Cantelli lemma requires no
independence between windows. Intersect over positive rational tolerances.
-/

@[expose] public section

open MeasureTheory Filter Real
open scoped ENNReal Topology
noncomputable section
namespace PrimeGrid

theorem dyadic_top : Tendsto (fun m : ℕ => (2 : ℕ) ^ m) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

def bad (ε : ℝ) (m : ℕ) := {w : Ω | ENNReal.ofReal (ε ^ 2) ≤ supLoss (2 ^ m) w}

theorem markov_dyadic {ε : ℝ} (he : 0 < ε) : ∀ᶠ m : ℕ in atTop,
    μ (bad ε m) ≤ ENNReal.ofReal (C / scale (2 ^ m)) / ENNReal.ofReal (ε ^ 2) := by
  filter_upwards [dyadic_top.eventually maximal_eventually] with m hm
  exact (meas_ge_le_lintegral_div (measurable_supLoss _).aemeasurable
    (ENNReal.ofReal_pos.mpr (pow_pos he 2)).ne' ENNReal.ofReal_ne_top).trans
    (ENNReal.div_le_div_right hm _)

private theorem dyadic_summable {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, (∑' m : ℕ, μ (bad ε (m + N))) ≠ ∞ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((markov_dyadic he).and (dyadic_top.eventually scale_ge))
  let a := ENNReal.ofReal C / ENNReal.ofReal (ε ^ 2)
  let z := ENNReal.ofReal (1 / 2)
  have hz : z < 1 := by unfold z; norm_num
  have ha : a ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.mpr (pow_pos he 2)).ne'
  refine ⟨N, ne_of_lt (lt_of_le_of_lt (b := ∑' m : ℕ, a * z ^ m) ?_ ?_)⟩
  · refine ENNReal.tsum_le_tsum fun m => ?_
    obtain ⟨h₁, h₂⟩ := hN (m + N) (Nat.le_add_left _ _)
    have hd : (2 : ℝ) ^ m ≤ scale (2 ^ (m + N)) :=
      le_trans (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2)
        (Nat.le_add_right m N))) h₂
    refine h₁.trans ((ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left C_pos.le (by positivity) hd)) _).trans ?_)
    have heq : C / (2 : ℝ) ^ m = C * (1 / 2) ^ m := by rw [one_div, inv_pow, div_eq_mul_inv]
    rw [heq, ENNReal.ofReal_mul C_pos.le, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact le_of_eq (by unfold a z; simp only [div_eq_mul_inv]; ac_rfl)
  · rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ha
      (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hz).ne'))

theorem dyadic_ae :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∀ r : ℕ, |ratio (2 ^ m) r w - 1| < ε := by
  have ha : ∀ᵐ w ∂μ, ∀ e : {x : ℚ // 0 < x}, ∀ᶠ m : ℕ in atTop,
      w ∉ bad (e.val : ℝ) m := by
    refine ae_all_iff.mpr fun e => ?_
    obtain ⟨N, hN⟩ := dyadic_summable (show (0 : ℝ) < e.val by exact_mod_cast e.property)
    filter_upwards [ae_eventually_notMem (μ := μ) (s := fun m => bad e.val (m + N)) hN] with w hw
    obtain ⟨k, hk⟩ := eventually_atTop.1 hw
    filter_upwards [eventually_ge_atTop (k + N)] with m hm
    simpa only [Nat.sub_add_cancel (show N ≤ m by omega)] using hk (m - N) (by omega)
  filter_upwards [ha] with w hw ε he
  obtain ⟨e, h₁, h₂⟩ := exists_rat_btwn he
  filter_upwards [hw ⟨e, by exact_mod_cast h₁⟩] with m hm r
  rcases le_total (2 ^ m) r with hr | hr
  · have hlt : supLoss (2 ^ m) w < ENNReal.ofReal ((e : ℝ) ^ 2) := lt_of_not_ge hm
    have hl : loss (2 ^ m) r w ≤ supLoss (2 ^ m) w :=
      le_iSup_of_le r (le_iSup_of_le hr le_rfl)
    have hs := (ENNReal.ofReal_lt_ofReal_iff (pow_pos h₁ 2)).mp (hl.trans_lt hlt)
    exact lt_trans (by nlinarith [abs_nonneg (ratio (2 ^ m) r w - 1)]) h₂
  · simpa [ratio, FP_empty hr, VP_empty hr] using he

end PrimeGrid
end
