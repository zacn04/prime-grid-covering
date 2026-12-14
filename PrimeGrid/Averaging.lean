module
public import PrimeGrid.Model

/-!
# Resampling and the corrected martingale

The exchange bijection makes it possible to integrate over a fresh copy
of just one coordinate. The remaining coordinates stay fixed. The next
mass uses only the past and that coordinate. The set-integral test gives
a mathlib martingale. See also `PrimeGrid.Laws` for conditional expectations.
-/

@[expose] public section

open MeasureTheory Set Function
open scoped BigOperators
noncomputable section
namespace PrimeGrid

variable {n : ℕ} {d : Fin n → ℕ}

def avg (i : Fin n) (f : Sample d → ℝ) (w : Sample d) : ℝ :=
  𝔼 a : Fin (d i), f (update w i a)

theorem update_agree (i : Fin n) (w : Sample d) (a : Fin (d i)) :
    Agree i.val (update w i a) w :=
  fun _ h => update_of_ne (Fin.ne_of_val_ne (ne_of_lt h)) _ _

/-- Exchange an independent fresh digit with coordinate i. -/
private def exchange (d : Fin n → ℕ) (i : Fin n) :
    (Sample d × Fin (d i)) ≃ (Sample d × Fin (d i)) where
  toFun z := (update z.1 i z.2, z.1 i)
  invFun z := (update z.1 i z.2, z.1 i)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

theorem resample (i : Fin n) [NeZero (d i)] (f : Sample d → ℝ) :
    (𝔼 w, avg i f w) = 𝔼 w, f w := by
  unfold avg
  rw [← Finset.expect_product', Finset.univ_product_univ]
  have he := Fintype.expect_equiv (exchange d i)
    (fun z => f (update z.1 i z.2)) (fun z => f z.1) (fun _ => rfl)
  rw [he, ← Finset.univ_product_univ, Finset.expect_product]
  simp

theorem F_resampled (d : Fin n → ℕ) (i : Fin n) (w : Sample d) (a : Fin (d i)) :
    F d (i.val + 1) (update w i a) = F d i w - hit (U d i w) (d i) a := by
  rw [F_step, F_known d i (update_agree i w a), U_known (update_agree i w a), update_self]

theorem mean_hit (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (i : Fin n) (w : Sample d) :
    (𝔼 a : Fin (d i), hit (U d i w) (d i) a) =
      (F d i w - 1 / (2 * (d i : ℝ))) / (d i : ℝ) := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin,
    sum_hit (U_subset d i w) (hd i) (tail_subset hd hs i w)]
  rfl

theorem conditional_F (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (i : Fin n) (w : Sample d) :
    avg i (F d (i.val + 1)) w =
      factor (d i) * F d i w + 1 / (2 * (d i : ℝ) ^ 2) := by
  have hp : 0 < d i := lt_of_lt_of_le (by decide) (hd i)
  have : NeZero (d i) := ⟨hp.ne'⟩
  simp only [avg, F_resampled, Finset.expect_sub_distrib, Fintype.expect_const, mean_hit hd hs,
    factor]
  field_simp
  ring

theorem centered_bound {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) (c : ℝ) :
    (𝔼 a, ((c - g a) - (𝔼 x : α, (c - g x))) ^ 2) ≤ 𝔼 a, g a ^ 2 := by
  let m := 𝔼 a, g a
  have e (a : α) : ((c - g a) - (𝔼 x : α, (c - g x))) ^ 2 =
      g a ^ 2 - 2 * m * g a + m ^ 2 := by
    rw [Finset.expect_sub_distrib, Fintype.expect_const]
    change ((c - g a) - (c - m)) ^ 2 = _
    ring
  simp_rw [e]
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Fintype.expect_const]
  unfold m
  nlinarith [sq_nonneg (𝔼 a, g a)]

theorem conditional_variance (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (i : Fin n)
    (w : Sample d) :
    (𝔼 a : Fin (d i), (F d (i.val + 1) (update w i a) - avg i (F d (i.val + 1)) w) ^ 2)
      ≤ F d i w / (d i : ℝ) ^ 2 := by
  have hp : 0 < d i := lt_of_lt_of_le (by decide) (hd i)
  have : NeZero (d i) := ⟨hp.ne'⟩
  simp only [avg, F_resampled]
  refine (centered_bound (fun a : Fin (d i) => hit (U d i w) (d i) a) (F d i w)).trans ?_
  have h : (𝔼 a : Fin (d i), hit (U d i w) (d i) a ^ 2) ≤
      𝔼 a : Fin (d i), (hit (U d i w) (d i) a * (1 / (d i : ℝ))) :=
    Finset.expect_le_expect fun a _ => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hit_le _ (hd i) _) (hit_nonneg _ _ _)
  refine h.trans ?_
  rw [← Finset.expect_mul, mean_hit hd hs]
  field_simp
  linarith

theorem conditional_M (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (i : Fin n) (w : Sample d) :
    avg i (M d (i.val + 1)) w = M d i w := by
  have hp : 0 < d i := lt_of_lt_of_le (by decide) (hd i)
  have : NeZero (d i) := ⟨hp.ne'⟩
  rw [avg]
  simp only [M, Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.expect_div]
  rw [← avg, conditional_F hd hs, b_step, V_step]
  have hv := V_pos hd i
  have hf := factor_pos (hd i)
  field_simp
  ring

/-- A finite conditional average tested against any function of the past. -/
theorem test_avg (i : Fin n) [NeZero (d i)] {g : Sample d → ℝ} (hg : Known i.val g)
    (f : Sample d → ℝ) : (𝔼 w, g w * f w) = 𝔼 w, g w * avg i f w := by
  rw [← resample i (fun w => g w * f w)]
  refine Finset.expect_congr rfl fun w _ => ?_
  rw [avg, avg, Finset.mul_expect]
  exact Finset.expect_congr rfl fun a _ => by rw [hg (update_agree i w a)]

theorem M_test (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (i : Fin n)
    {g : Sample d → ℝ} (hg : Known i.val g) :
    (𝔼 w, g w * M d (i.val + 1) w) = 𝔼 w, g w * M d i w := by
  have : NeZero (d i) := ⟨by have := hd i; omega⟩
  simp_rw [test_avg i hg (M d (i.val + 1)), conditional_M hd hs]

theorem martingale (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) :
    Martingale (M d) (filtration d) (law d) := by
  have := sample_nonempty hd
  refine martingale_of_setIntegral_eq_succ (fun j => (M_known d j).meas.stronglyMeasurable)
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
  · rw [frozen d (le_of_not_gt hj)]

theorem expect_M (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (j : ℕ) :
    (𝔼 w, M d j w) = 1 := by
  have := sample_nonempty hd
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hj : j < n
    · have he := M_test hd hs ⟨j, hj⟩ (g := fun _ => 1) (fun _ _ _ => rfl)
      simpa using he.trans (by simpa using ih : (𝔼 w, 1 * M d (⟨j, hj⟩ : Fin n).val w) = 1)
    · rw [frozen d (le_of_not_gt hj), ih]

theorem expect_F (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (j : ℕ) :
    (𝔼 w, F d j w) = V d j * (1 + b d j) := by
  have := sample_nonempty hd
  have he := expect_M hd hs j
  simp only [M, Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.expect_div] at he
  rw [mul_comm, ← div_eq_iff (V_pos hd j).ne']
  linarith

theorem integral_F (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (j : ℕ) :
    (∫ w, F d j w ∂law d) = V d j * (1 + b d j) := by
  have := sample_nonempty hd
  rw [integral_law, expect_F hd hs]

end PrimeGrid
end
