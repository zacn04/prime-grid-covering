module
public import PrimeGrid.Averaging

/-!
# One-step quadratic variation

The predictable multiplier in `D_test` may depend on the entire prefix.
Taking it equal to the current centered value removes the cross term.
The conditional variance controls the new square after division by the
square of the updated product.
-/

@[expose] public section

open MeasureTheory Function
open scoped BigOperators
noncomputable section
namespace PrimeGrid

variable {n : ℕ} {d : Fin n → ℕ}

def D (d : Fin n → ℕ) (j : ℕ) (w : Sample d) := M d j w - 1

@[simp] theorem D_zero (d : Fin n → ℕ) (w : Sample d) : D d 0 w = 0 := by simp [D]

theorem D_known (d : Fin n → ℕ) (j : ℕ) : Known j (D d j) :=
  fun _ _ h => by rw [D, D, M_known d j h]

theorem D_test (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (i : Fin n)
    {g : Sample d → ℝ} (hg : Known i.val g) :
    (𝔼 w, g w * (D d (i.val + 1) w - D d i w)) = 0 := by
  simp only [D, sub_sub_sub_cancel_right, mul_sub, Finset.expect_sub_distrib,
    M_test hd hs i hg, sub_self]

theorem delta_bound (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (i : Fin n) (w : Sample d) :
    avg i (fun v => (D d (i.val + 1) v - D d i v) ^ 2) w ≤
      F d i w / ((d i : ℝ) ^ 2 * V d (i.val + 1) ^ 2) := by
  have hp : 0 < d i := lt_of_lt_of_le (by decide) (hd i)
  have : NeZero (d i) := ⟨hp.ne'⟩
  have hm := conditional_M hd hs i w
  simp only [avg, M, Finset.expect_sub_distrib, Fintype.expect_const, ← Finset.expect_div] at hm
  have hc := div_le_div_of_nonneg_right (conditional_variance hd hs i w)
    (sq_nonneg (V d (i.val + 1)))
  rw [← div_mul_eq_div_div, Finset.expect_div] at hc
  refine le_trans (le_of_eq ?_) hc
  refine Finset.expect_congr rfl fun a _ => ?_
  simp only [D, sub_sub_sub_cancel_right, M_known d i (update_agree i w a)]
  rw [M, M, ← hm, sub_sub_sub_cancel_right, ← sub_div, div_pow, avg]

theorem second_step (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (i : Fin n) :
    (𝔼 w, D d (i.val + 1) w ^ 2) =
      (𝔼 w, D d i w ^ 2) + (𝔼 w, (D d (i.val + 1) w - D d i w) ^ 2) := by
  have he (w : Sample d) : D d (i.val + 1) w ^ 2 =
      D d i w ^ 2 + (D d (i.val + 1) w - D d i w) ^ 2 +
      2 * (D d i w * (D d (i.val + 1) w - D d i w)) := by ring
  conv_lhs => enter [2, w]; rw [he]
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, ← Finset.mul_expect,
    D_test hd hs i (D_known d i), mul_zero, add_zero]

end PrimeGrid
end
