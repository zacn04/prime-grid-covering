module
public import PrimeGrid.General.Model

/-!
# Conditional variance and the finite corrected martingale
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

open Function
variable {n : ℕ} {d : Fin n → ℕ} {c : ℝ}

theorem integral_actual_le (hc : 0 < c) (p : ℕ) {T : Set ℝ} (hu : T ⊆ Icc 0 1)
    (hm : MeasurableSet T) : (∫ x in T, actual c p x) ≤ (2*c+1) * volume.real T := by
  apply (setIntegral_mono_on (actual_int hc hu p)
    (integrableOn_const (C:=2*c+1) (finite_unit hu)) hm
    (fun x _ => (actual_le ..).trans (g_bound hc _))).trans
  rw [setIntegral_const, smul_eq_mul, mul_comm]

theorem conditional_variance (hc : 0 < c) (hd : ∀ i, 2 ≤ d i)
    (i : Fin n) (w : Sample d) :
    (𝔼 a : Fin (d i), (F c d (i.val+1) (update w i a) - avg i (F c d (i.val+1)) w)^2)
      ≤ edge c * F c d i w / (d i : ℝ)^2 := by
  have : NeZero (d i) := ⟨by have := hd i; omega⟩
  simp only [avg, F_update]
  apply (PrimeGrid.centered_bound (fun a : Fin (d i) => hit c (U c d i w) (d i) a)
    (F c d i w)).trans
  have h : (𝔼 a : Fin (d i), hit c (U c d i w) (d i) a ^ 2) ≤
      𝔼 a : Fin (d i), hit c (U c d i w) (d i) a * (2*c / d i) :=
    Finset.expect_le_expect fun a _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hit_bound hc _ _ _) measureReal_nonneg
  apply h.trans
  rw [← Finset.expect_mul, mean_hit c hd]
  have hu := integral_actual_le hc (d i) (U_subset c d i w) (U_measurable ..)
  apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hu (Nat.cast_nonneg (d i)))
    (by positivity : (0:ℝ) ≤ 2*c / d i)).trans
  unfold edge F
  exact le_of_eq (by ring)

theorem condExp_centered_sq (hc : 0 < c) (hd : ∀ i, 2 ≤ d i) (i : Fin n) :
    (law d)[fun w => (F c d (i.val+1) w - avg i (F c d (i.val+1)) w)^2 | filtration d i]
      ≤ᵐ[law d] fun w => edge c * F c d i w / (d i : ℝ)^2 := by
  have hk := known_avg i (F_known c d (i.val+1))
  have hf : Known (i.val+1) (fun w => (F c d (i.val+1) w - avg i (F c d (i.val+1)) w)^2) := by
    intro w v hw
    simp only [F_known c d _ hw, hk (hw.mono (Nat.le_succ _))]
  filter_upwards [condExp_eq_avg hd i hf] with w hw
  rw [hw, avg]
  simp only [show ∀ a, avg i (F c d (i.val+1)) (update w i a) =
      avg i (F c d (i.val+1)) w from fun a => hk (update_agree i w a)]
  exact conditional_variance hc hd i w

theorem condExp_variance (hc : 0 < c) (hd : ∀ i, 2 ≤ d i) (i : Fin n) :
    (law d)[fun w => (F c d (i.val+1) w -
      (law d)[F c d (i.val+1) | filtration d i] w)^2 | filtration d i]
      ≤ᵐ[law d] fun w => edge c * F c d i w / (d i : ℝ)^2 := by
  refine Filter.EventuallyLE.trans (condExp_congr_ae ?_).le (condExp_centered_sq hc hd i)
  filter_upwards [condExp_eq_avg hd i (F_known c d (i.val+1))] with w hw
  simp only [hw]

theorem conditional_M (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) (i : Fin n) (w : Sample d) :
    avg i (M c d (i.val+1)) w = M c d i w := by
  have hp : 0 < d i := lt_of_lt_of_le (by decide) (hd i)
  have : NeZero (d i) := ⟨hp.ne'⟩
  rw [avg]
  have hD (a : Fin (d i)) := D_predictable c d i (update_agree i w a)
  simp only [M, X, hD, Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.expect_div]
  rw [← avg, conditional_F c hd, D_step, v_step]
  have hv := v_pos hd hs i
  have hf := fac_pos (hs i) hp
  field_simp
  ring

theorem M_test (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) (i : Fin n)
    {g : Sample d → ℝ} (hg : Known i.val g) :
    (𝔼 w, g w * M c d (i.val+1) w) = 𝔼 w, g w * M c d i w := by
  have : NeZero (d i) := ⟨by have := hd i; omega⟩
  simp_rw [test_avg i hg (M c d (i.val+1)), conditional_M hd hs]

theorem martingale (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) :
    Martingale (M c d) (filtration d) (law d) := by
  have := sample_nonempty hd
  refine martingale_of_setIntegral_eq_succ (fun j => (M_known c d j).meas.stronglyMeasurable)
    (fun _ => Integrable.of_finite) ?_
  intro j s h
  by_cases hj : j < n
  · let i : Fin n := ⟨j, hj⟩
    have h' : MeasurableSet s := filtration d |>.le j s h
    have hk : Known i.val (s.indicator (fun _ => (1 : ℝ))) := by
      intro w v hw
      have he : w ∈ s ↔ v ∈ s := h hw
      by_cases hw' : w ∈ s <;> simp [hw', ← he]
    rw [← integral_indicator h', ← integral_indicator h', integral_law, integral_law]
    simpa only [← Set.indicator_mul_left, one_mul] using (M_test hd hs i hk).symm
  · rw [M_frozen c d (le_of_not_gt hj)]

theorem expect_M (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) (j : ℕ) :
    (𝔼 w, M c d j w) = 1 := by
  have := sample_nonempty hd
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < n
    · have he := M_test hd hs ⟨j, hj⟩ (g := fun _ => 1) (fun _ _ _ => rfl)
      simpa using he.trans (by simpa using ih :
        (𝔼 w, 1 * M c d (⟨j, hj⟩ : Fin n).val w) = 1)
    · rw [M_frozen c d (le_of_not_gt hj), ih]

theorem square_integrable (hd : ∀ i, 2 ≤ d i) (c : ℝ) (j : ℕ) :
    Integrable (fun w => M c d j w ^ 2) (law d) := by
  have := sample_nonempty hd
  exact Integrable.of_finite

theorem expect_F (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) (j : ℕ) :
    (𝔼 w, F c d j w) = v c d j * (1 + 𝔼 w, D c d j w) := by
  have h := expect_M hd hs j
  simp only [M, X, Finset.expect_sub_distrib, ← Finset.expect_div] at h
  rw [mul_comm, ← div_eq_iff (v_pos hd hs j).ne']
  linarith

theorem F_le_product (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) {j : ℕ} (hj : j ≤ n) :
    (𝔼 w, F c d j w) ≤ v c d j * (1 + 𝔼 w, variation c d n w) := by
  rw [expect_F hd hs]
  apply mul_le_mul_of_nonneg_left _ (v_pos hd hs _).le
  exact add_le_add le_rfl (Finset.expect_le_expect fun w _ =>
    (le_abs_self _).trans ((D_bound hd hs j w).trans (variation_mono hd hs w hj)))

theorem Y_test (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) (i : Fin n)
    {g : Sample d → ℝ} (hg : Known i.val g) :
    (𝔼 w, g w * (Y c d (i.val+1) w - Y c d i w)) = 0 := by
  simp only [Y, sub_sub_sub_cancel_right, mul_sub, Finset.expect_sub_distrib,
    M_test hd hs i hg, sub_self]

theorem doob_L2 (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) :
    (𝔼 w, absMax (Y c d) n w ^ 2) ≤ 4 * (𝔼 w, Y c d n w ^ 2) :=
  doob_L2_of_test (Y_zero c d) (Y_known c d) (fun i _ hg => Y_test hd hs i hg)

theorem increment_variance (hc : 0 < c) (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i)
    (i : Fin n) (w : Sample d) :
    avg i (fun z => (Y c d (i.val+1) z - Y c d i z)^2) w ≤
      edge c * F c d i w / (d i : ℝ)^2 / v c d (i.val+1)^2 := by
  have : NeZero (d i) := ⟨by have := hd i; omega⟩
  have hM := conditional_M hd hs i w
  have hD (a : Fin (d i)) := D_predictable c d i (update_agree i w a)
  unfold avg at hM
  simp only [M, X, hD, Finset.expect_sub_distrib, Fintype.expect_const,
    ← Finset.expect_div] at hM
  have hh := div_le_div_of_nonneg_right (conditional_variance hc hd i w)
    (sq_nonneg (v c d (i.val+1)))
  rw [Finset.expect_div] at hh
  apply le_trans (le_of_eq _) hh
  apply Finset.expect_congr rfl
  intro a _
  simp only [Y, sub_sub_sub_cancel_right, M_known c d i (update_agree i w a)]
  rw [M, M, X, X, hD, ← hM, sub_sub_sub_cancel_right, ← sub_div, div_pow, avg]

theorem second_step (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) (i : Fin n) :
    (𝔼 w, Y c d (i.val+1) w ^ 2) =
      (𝔼 w, Y c d i w ^ 2) + (𝔼 w, (Y c d (i.val+1) w - Y c d i w)^2) := by
  have he (w : Sample d) : Y c d (i.val+1) w ^ 2 =
      Y c d i w ^ 2 + (Y c d (i.val+1) w - Y c d i w)^2 +
      2 * (Y c d i w * (Y c d (i.val+1) w - Y c d i w)) := by ring
  conv_lhs => enter [2, w]; rw [he]
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.mul_expect,
    Y_test hd hs i (Y_known c d i), mul_zero, add_zero]

end PrimeGrid.General
end
