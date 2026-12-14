module
public import PrimeGrid.Variance

/-!
# Summing the variance bounds

Orthogonality gives an exact identity in `second_sum`. In `second_chain`
the first inequality comes from the geometric estimate. The middle equality
uses the expectation formula and the product recursion.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PrimeGrid

variable {n : ℕ} {d : Fin n → ℕ}

theorem orthogonal (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) {i k : Fin n} (h : i < k) :
    (𝔼 w, (M d (i.val + 1) w - M d i w) * (M d (k.val + 1) w - M d k w)) = 0 := by
  have hg : Known k.val (fun w => M d (i.val + 1) w - M d i w) :=
    fun _ _ hw => congrArg₂ (· - ·) (M_known d _ (hw.mono h))
      (M_known d _ (hw.mono h.le))
  simpa only [D, sub_sub_sub_cancel_right] using D_test hd hs k hg

theorem second_sum (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) {j : ℕ} (hj : j ≤ n) :
    (𝔼 w, D d j w ^ 2) = ∑ i ∈ past n j, 𝔼 w, (D d (i.val + 1) w - D d i w) ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    let i : Fin n := ⟨j, hj⟩
    change (𝔼 w, D d (i.val + 1) w ^ 2) = ∑ k ∈ past n (i.val + 1), _
    rw [second_step hd hs, past_step, Finset.sum_insert (by simp), add_comm]
    exact congrArg (_ + ·) (ih (Nat.le_of_succ_le hj))

/-- The equality in the variance calculation belongs to the two upper bounds. -/
theorem second_chain (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) :
    let s := ∑ i : Fin n, (𝔼 w, F d i w) / ((d i : ℝ) ^ 2 * V d (i.val + 1) ^ 2)
    let t := ∑ i : Fin n, (1 + b d i) / ((d i : ℝ) * (d i - 1 : ℝ) * V d (i.val + 1))
    (𝔼 w, |M d n w - 1| ^ 2) ≤ s ∧ s = t ∧ t ≤ (1 + b d n) * A d n := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [sq_abs, show ∀ w, M d n w - 1 = D d n w from fun _ => rfl,
      second_sum hd hs (le_refl n), past_all]
    refine Finset.sum_le_sum fun i _ => ?_
    have : NeZero (d i) := ⟨by have := hd i; omega⟩
    rw [← resample i (fun w => (D d (i.val + 1) w - D d i w) ^ 2), Finset.expect_div]
    exact Finset.expect_le_expect fun w _ => delta_bound hd hs i w
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hp : (1 : ℝ) < d i := by exact_mod_cast hd i
    have hv := V_pos hd i
    have hf := factor_pos (hd i)
    have h1 : 0 < (d i : ℝ) - 1 := by linarith
    rw [expect_F hd hs, V_step]
    field_simp
    unfold factor
    field_simp
  · rw [A, past_all, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hp : (1 : ℝ) < d i := by exact_mod_cast hd i
    have h1 : 0 < (d i : ℝ) - 1 := by linarith
    have hv := V_pos hd (i.val + 1)
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (by gcongr; exact b_mono hd i.isLt.le) (by positivity)

theorem second_moment (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) :
    (𝔼 w, D d n w ^ 2) ≤ (1 + b d n) * A d n := by
  obtain ⟨h₁, h₂, h₃⟩ := second_chain hd hs
  simpa only [D, sq_abs] using h₁.trans (h₂.le.trans h₃)

end PrimeGrid
end
