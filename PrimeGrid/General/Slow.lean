module
public import PrimeGrid.General.Square

/-!
# The fractional-exponent prime series by discrete partial summation
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

variable {b x y : ℝ} {p q r : ℕ}

def slow (b : ℝ) (p : ℕ) : ℝ := log p ^ (b-1) / p
def damp (b : ℝ) (p : ℕ) : ℝ := log p ^ (b-2)
def remaining (b : ℝ) (p : ℕ) :=
  log p ^ (b-1) / (1-b) + (B - E p) * damp b p
def slowConst (b : ℝ) := 1/(1-b) + 2*B

/-- A one-step integral comparison, valid without a mesh-size restriction. -/
theorem power_difference (hb : b < 1) (hx : 0 < x) (hy : 0 < y) :
    (y-x) * y ^ (b-2) ≤ x ^ (b-1)/(1-b) - y ^ (b-1)/(1-b) := by
  have h := mul_le_mul_of_nonpos_left (Real.log_le_sub_one_of_pos (div_pos hx hy))
    (sub_nonpos.mpr hb.le)
  have he := (add_le_add h (le_refl (1:ℝ))).trans (add_one_le_exp _)
  rw [mul_comm _ (log _), ← Real.rpow_def_of_pos (div_pos hx hy),
    Real.div_rpow hx.le hy.le, le_div_iff₀ (Real.rpow_pos_of_pos hy _)] at he
  rw [show b-2 = b-1-1 by ring, Real.rpow_sub_one hy.ne' (b-1),
    ← sub_div, le_div_iff₀ (by linarith : 0 < 1-b)]
  field_simp at he ⊢
  linarith

theorem slow_le_cost (b : ℝ) (hp : p.Prime) :
    slow b p ≤ cost p * damp b p := by
  have hl := log_nat_pos hp.two_le
  have he := log_le_sub_one_of_pos (factor_pos hp.two_le)
  have hh : 1/(p:ℝ) ≤ -log (factor p) := by unfold factor at he ⊢; linarith
  have hd : 0 ≤ log p * damp b p := mul_nonneg hl.le
    (Real.rpow_pos_of_pos hl _).le
  rw [cost, mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hh hd)
  rw [slow, damp, show b-2 = b-1-1 by ring, Real.rpow_sub_one hl.ne' (b-1)]
  field_simp

def slowSum (b : ℝ) (p : ℕ) := ∑ i ∈ p.primesLE, slow b i

private theorem slow_jump (b : ℝ) (p : ℕ) :
    slowSum b (p+1) - slowSum b p ≤ (S (p+1) - S p) * damp b (p+1) := by
  unfold slowSum S
  rw [prime_sum_step, prime_sum_step]
  split
  · rename_i h
    simpa only [add_sub_cancel_left] using slow_le_cost b h
  · simp

private theorem damp_anti (hb : b < 1) (hp : 2 ≤ p) :
    damp b (p+1) ≤ damp b p := by
  apply Real.rpow_le_rpow_of_nonpos (log_nat_pos hp) _ (by linarith)
  exact log_le_log (by positivity) (by push_cast; linarith)

private theorem slow_step (hb : b < 1) (hp : 2 ≤ p) :
    slowSum b (p+1) - slowSum b p ≤ remaining b p - remaining b (p+1) := by
  have hx := log_nat_pos hp
  have hy := log_nat_pos (show 2 ≤ p+1 by omega)
  have he := sub_nonneg.mpr (le_trans (le_abs_self _) (first_mertens (n:=p) (by omega)))
  have hl := mul_le_mul_of_nonneg_left (damp_anti hb hp) he
  have hd := power_difference hb hx hy
  have heq : S (p+1) - S p = log (p+1:ℕ) - log p + E (p+1) - E p := by
    unfold E
    ring
  apply (slow_jump b p).trans
  rw [heq]
  unfold remaining damp at *
  linarith

theorem remaining_nonneg (hb : b < 1) (hp : 2 ≤ p) : 0 ≤ remaining b p := by
  have he := (abs_le.mp (first_mertens (n:=p) (by omega))).2
  have hx := log_nat_pos hp
  have := sub_nonneg.mpr he
  have := sub_pos.mpr hb
  unfold remaining damp
  positivity

theorem slow_tail (hb : b < 1) (hq : 2 ≤ q) (hr : q ≤ r) :
    ∑ p ∈ primes q r, slow b p ≤ remaining b q := by
  have he : slowSum b r - slowSum b q ≤ remaining b q - remaining b r := by
    induction r, hr using Nat.le_induction with
    | base => simp
    | succ r hr ih => linarith [slow_step hb (hq.trans hr)]
  have hh : (∑ p ∈ primes q r, slow b p) + slowSum b q = slowSum b r :=
    Finset.sum_sdiff (Nat.primesLE_mono hr)
  linarith [remaining_nonneg hb (hq.trans hr)]

theorem remaining_bound (b : ℝ) (hq : 2 ≤ q) (hl : 1 ≤ log q) :
    remaining b q ≤ slowConst b * log q ^ (b-1) := by
  have ht := log_nat_pos hq
  have h₁ := abs_le.mp (first_mertens (n:=q) (by omega))
  have hd : damp b q ≤ log q ^ (b-1) := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have he : 0 ≤ damp b q := (Real.rpow_pos_of_pos ht _).le
  have ha := mul_le_mul (show B-E q ≤ 2*B by linarith) hd he
    (by have := B_pos; positivity)
  rw [remaining, slowConst, add_mul, one_div, inv_mul_eq_div]
  exact add_le_add le_rfl ha

theorem slow_bound (hb : b < 1) (hq : 2 ≤ q) (hl : 1 ≤ log q) (hr : q ≤ r) :
    (∑ p ∈ primes q r, slow b p) / (log q ^ b) ≤ slowConst b / log q := by
  have ht := log_nat_pos hq
  apply (div_le_div_of_nonneg_right ((slow_tail hb hq hr).trans
    (remaining_bound b hq hl)) (Real.rpow_pos_of_pos ht b).le).trans
  rw [Real.rpow_sub_one ht.ne' b]
  have := Real.rpow_pos_of_pos ht b
  exact le_of_eq (by field_simp)

theorem slow_series (hb : b < 1) (hq : 2 ≤ q) (hl : 1 ≤ log q) :
    Summable (tailTerm q (slow b)) ∧
      (∑' p, tailTerm q (slow b) p) / log q ^ b ≤ slowConst b / log q := by
  have ht := Real.rpow_pos_of_pos (log_nat_pos hq) b
  rw [div_le_iff₀ ht]
  exact prime_series (fun p _ hp => div_nonneg
    (Real.rpow_pos_of_pos (log_nat_pos hp.two_le) _).le (by positivity))
    (fun _ hr => (div_le_iff₀ ht).mp (slow_bound hb hq hl hr))

end PrimeGrid.General
end
