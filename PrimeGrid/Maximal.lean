module
public import PrimeGrid.Moments

/-!
# Strong finite maximal estimate

Write x for the current centered value and y for its absolute running maximum.
Updating the record to max |z| y decreases the potential at the new value z.
The remaining change is bounded by a predictable multiple of the increment.
Taking expectations and completing the square yields the factor 4.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PrimeGrid

theorem le_peak (f : ℕ → ℝ) {j k : ℕ} (h : k ≤ j) : f k ≤ peak f j :=
  Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem peak_le (f : ℕ → ℝ) {j : ℕ} {r : ℝ} (h : ∀ k ≤ j, f k ≤ r) : peak f j ≤ r :=
  Finset.sup'_le _ _ fun k hk => h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

@[simp] theorem peak_zero (f : ℕ → ℝ) : peak f 0 = f 0 := by simp [peak]

theorem peak_step (f : ℕ → ℝ) (j : ℕ) :
    peak f (j + 1) = max (f (j + 1)) (peak f j) := by
  exact le_antisymm (peak_le f fun k hk =>
    if h : k = j + 1 then h ▸ le_max_left _ _ else le_max_of_le_right (le_peak f (by omega)))
    (max_le (le_peak f le_rfl) (peak_le f fun k hk => le_peak f (by omega)))

/-- The potential has nonpositive expected increment, even when the record changes. -/
private def potential (y x : ℝ) := y ^ 2 - 2 * y * |x|
private def stake (y x : ℝ) := if 0 ≤ x then 2 * y else -(2 * y)

private theorem record_step (x z y : ℝ) (hy : 0 ≤ y) :
    potential (max |z| y) z ≤ potential y x - stake y x * (z - x) := by
  have hm : potential (max |z| y) z ≤ potential y z := by
    rcases le_total |z| y with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, potential, potential]
      nlinarith [sq_nonneg (y - |z|)]
  apply hm.trans
  unfold potential stake
  split
  · rename_i hx
    rw [abs_of_nonneg hx]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self z) hy]
  · rename_i hx
    rw [abs_of_neg (lt_of_not_ge hx)]
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs z) hy]

variable {n : ℕ} {d : Fin n → ℕ}

def recordAbs (d : Fin n → ℕ) (j : ℕ) (w : Sample d) :=
  peak (fun k => |D d k w|) j

theorem record_known (d : Fin n → ℕ) (j : ℕ) : Known j (recordAbs d j) := by
  intro w v h
  exact Finset.sup'_congr Finset.nonempty_range_add_one rfl fun k hk =>
    congrArg abs (D_known d k (h.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))

theorem record_nonneg (d : Fin n → ℕ) (j : ℕ) (w : Sample d) : 0 ≤ recordAbs d j w :=
  (abs_nonneg (D d j w)).trans (le_peak (fun k => |D d k w|) le_rfl)

/-- Absolute running maximum for any adapted process on this finite law. -/
def absMax (Y : ℕ → Sample d → ℝ) (j : ℕ) (w : Sample d) :=
  peak (fun k => |Y k w|) j

theorem absMax_nonneg (Y : ℕ → Sample d → ℝ) (j : ℕ) (w : Sample d) : 0 ≤ absMax Y j w :=
  (abs_nonneg (Y j w)).trans (le_peak (fun k => |Y k w|) le_rfl)

section Generic
variable {Y : ℕ → Sample d → ℝ}
  (h0 : ∀ w, Y 0 w = 0) (had : ∀ j, Known j (Y j))
  (ht : ∀ i : Fin n, ∀ {g : Sample d → ℝ}, Known i.val g →
    (𝔼 w, g w * (Y (i.val+1) w - Y i.val w)) = 0)

private theorem absMax_known (j : ℕ) (had : ∀ j, Known j (Y j)) : Known j (absMax Y j) := by
  intro w v h
  exact Finset.sup'_congr Finset.nonempty_range_add_one rfl fun k hk =>
    congrArg abs (had k (h.mono (Nat.le_of_lt_succ (Finset.mem_range.mp hk))))

include h0 had ht in
private theorem potential_bound {j : ℕ} (hj : j ≤ n) :
    (𝔼 w, potential (absMax Y j w) (Y j w)) ≤ 0 := by
  induction j with
  | zero => simp [absMax, potential, h0]
  | succ j ih =>
    let i : Fin n := ⟨j, hj⟩
    let g := fun w => stake (absMax Y j w) (Y j w)
    have hg : Known i.val g := fun w v h => by
      unfold g
      rw [absMax_known j had h, had j h]
    have hw (w : Sample d) : potential (absMax Y (j + 1) w) (Y (j + 1) w) ≤
        potential (absMax Y j w) (Y j w) - g w * (Y (j + 1) w - Y j w) := by
      rw [absMax, peak_step]
      exact record_step _ _ _ (absMax_nonneg Y j w)
    refine (Finset.expect_le_expect fun w _ => hw w).trans ?_
    rw [Finset.expect_sub_distrib, show (𝔼 w, g w * (Y (j + 1) w - Y j w)) = 0 from
      ht i hg, sub_zero]
    exact ih (Nat.le_of_succ_le hj)

include h0 had ht in
/-- Finite strong L² maximal inequality for the corrected martingale. -/
theorem doob_L2_of_test :
    (𝔼 w, absMax Y n w ^ 2) ≤ 4 * (𝔼 w, Y n w ^ 2) := by
  have hw (w : Sample d) : absMax Y n w ^ 2 ≤
      2 * potential (absMax Y n w) (Y n w) + 4 * Y n w ^ 2 := by
    unfold potential
    nlinarith [sq_nonneg (absMax Y n w - 2 * |Y n w|), sq_abs (Y n w)]
  refine (Finset.expect_le_expect fun w _ => hw w).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect]
  exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (potential_bound h0 had ht le_rfl))

end Generic

/-- The half-radius specialization of the finite strong L² inequality. -/
theorem doob_L2 (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) :
    (𝔼 w, recordAbs d n w ^ 2) ≤ 4 * (𝔼 w, D d n w ^ 2) :=
  doob_L2_of_test (D_zero d) (D_known d) (fun i _ hg => D_test hd hs i hg)

theorem maxErr_pointwise (hd : ∀ i, 2 ≤ d i) (w : Sample d) :
    maxErr d w ≤ 2 * recordAbs d n w ^ 2 + 2 * b d n ^ 2 := by
  refine peak_le _ fun k hk => ?_
  have hy : |D d k w| ≤ recordAbs d n w := le_peak (fun j => |D d j w|) hk
  have hy' := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hy'
  have hb := pow_le_pow_left₀ (b_nonneg hd k) (b_mono hd hk) 2
  have e : F d k w / V d k - 1 = D d k w + b d k := by unfold D M; ring
  rw [err, sq_abs, e]
  nlinarith [sq_nonneg (D d k w - b d k)]

/-- All horizons including zero. Under the product law each closed cell uses
the numerator at its own zero-based coordinate. -/
theorem finite_maximal (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) :
    (∫ w, maxErr d w ∂law d) ≤ 8 * (1 + b d n) * A d n + 2 * b d n ^ 2 := by
  have := sample_nonempty hd
  rw [integral_law]
  refine (Finset.expect_le_expect fun w _ => maxErr_pointwise hd w).trans ?_
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, Fintype.expect_const]
  linarith only [doob_L2 hd hs, second_moment hd hs]

end PrimeGrid
end
