module
public import PrimeGrid.Model
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Sum
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Factorial

/-!
# Finite prime tails and a first Mertens estimate

The weight log p / (p (p - 1)) occurs in both the prime tail and the error
when comparing factorial valuations with the logarithms of Euler factors.
The auxiliary quantity `budget` decreases by Chebyshev's upper bound.
This gives a uniform tail bound using only finite sums.
-/

@[expose] public section

open Finset Real Filter
open scoped Topology
noncomputable section
namespace PrimeGrid

/-- Primes in (q, r]. Empty also for r < q. -/
def primes (q r : ℕ) := r.primesLE \ q.primesLE

@[simp] theorem mem_primes {q r p : ℕ} :
    p ∈ primes q r ↔ q < p ∧ p ≤ r ∧ p.Prime := by
  simp only [primes, Finset.mem_sdiff, Nat.mem_primesLE]
  grind

def P (n : ℕ) := ∏ p ∈ n.primesLE, factor p
def VP (q r : ℕ) := ∏ p ∈ primes q r, factor p

theorem P_pos (n : ℕ) : 0 < P n :=
  prod_pos fun _ hp => factor_pos (Nat.two_le_of_mem_primesLE hp)

theorem VP_pos (q r : ℕ) : 0 < VP q r :=
  prod_pos fun _ hp => factor_pos (mem_primes.mp hp).2.2.two_le

theorem VP_eq {q r : ℕ} (h : q ≤ r) : VP q r = P r / P q :=
  (eq_div_iff (P_pos q).ne').mpr (prod_sdiff (Nat.primesLE_mono h))

theorem VP_le_one (q r : ℕ) : VP q r ≤ 1 :=
  prod_le_one₀ (fun _ hp => (factor_pos (mem_primes.mp hp).2.2.two_le).le)
    (fun _ _ => sub_le_self _ (by positivity))

theorem prime_sum_step (f : ℕ → ℝ) (n : ℕ) :
    (∑ p ∈ (n + 1).primesLE, f p) = (∑ p ∈ n.primesLE, f p) +
      if (n + 1).Prime then f (n + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split <;> simp [Nat.mem_primesLE, add_comm]

def weight (p : ℕ) := log (p : ℝ) / ((p : ℝ) * (p - 1 : ℝ))
def W (n : ℕ) := ∑ p ∈ n.primesLE, weight p

open Chebyshev

private def budget (n : ℕ) :=
  W n - theta n / ((n : ℝ) * (n + 1 : ℝ)) + 2 * log 4 / (n : ℝ)

private theorem W_step (n : ℕ) :
    W (n + 1) = W n + (theta (n + 1 : ℕ) - theta n) / (((n : ℝ) + 1) * n) := by
  rw [W, W, prime_sum_step, theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log,
    prime_sum_step]
  split <;> simp [weight]

private theorem budget_step {n : ℕ} (hn : 1 ≤ n) : budget (n + 1) ≤ budget n := by
  have h : (0 : ℝ) < n := by exact_mod_cast hn
  have ht := theta_le_log4_mul_x (x := ((n + 1 : ℕ) : ℝ)) (by positivity)
  rw [budget, budget, W_step]
  push_cast at ht ⊢
  field_simp
  nlinarith [log_pos (show (1 : ℝ) < 4 by norm_num), mul_le_mul_of_nonneg_left ht h.le]

private theorem budget_le {q r : ℕ} (hq : 1 ≤ q) (hr : q ≤ r) : budget r ≤ budget q := by
  induction r, hr using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (budget_step (hq.trans hk)).trans ih

private theorem W_le_budget {r : ℕ} (hr : 1 ≤ r) : W r ≤ budget r := by
  have h : (0 : ℝ) < r := by exact_mod_cast hr
  have ht := theta_le_log4_mul_x (x := (r : ℝ)) h.le
  unfold budget
  field_simp
  nlinarith [log_pos (show (1 : ℝ) < 4 by norm_num)]

/-- A finite tail estimate by telescoping the weighted Chebyshev bound. -/
theorem weight_tail {q r : ℕ} (hq : 1 ≤ q) (hr : q ≤ r) :
    ∑ p ∈ primes q r, weight p ≤ 2 * log 4 / q := by
  have h := (W_le_budget (hq.trans hr)).trans (budget_le hq hr)
  have hn := div_nonneg (theta_nonneg (q : ℝ)) (show (0 : ℝ) ≤ q * (q + 1 : ℝ) by positivity)
  rw [budget] at h
  have he : (∑ p ∈ primes q r, weight p) + W q = W r :=
    sum_sdiff (Nat.primesLE_mono hr)
  linarith

theorem W_bound {n : ℕ} (hn : 1 ≤ n) : W n ≤ 2 * log 4 := by
  simpa [primes, W] using weight_tail (q := 1) le_rfl hn

theorem log_factorial_sum (n : ℕ) :
    log (n.factorial : ℝ) =
      ∑ p ∈ n.primesLE, (n.factorial.factorization p : ℝ) * log p := by
  have he : n.factorial.primeFactors = n.primesLE := by
    ext p
    simp only [Nat.mem_primeFactors, Nat.mem_primesLE, Nat.factorial_ne_zero, ne_eq,
      not_false_eq_true, and_true]
    exact ⟨fun h => ⟨(Nat.Prime.dvd_factorial h.1).mp h.2, h.1⟩,
      fun h => ⟨h.2, (Nat.Prime.dvd_factorial h.2).mpr h.1⟩⟩
  have hp : ∏ p ∈ n.primesLE, (p : ℝ) ^ n.factorial.factorization p = (n.factorial : ℝ) := by
    rw [← he]
    exact_mod_cast Nat.prod_factorization_pow_eq_self n.factorial_ne_zero
  rw [← hp, log_prod]
  · simp only [log_pow]
  · exact fun p h => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primesLE h).ne_zero)

private theorem ord_lower {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n : ℝ) / p - 1 ≤ n.factorial.factorization p := by
  have hl : n / p ≤ n.factorial.factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
    simpa using single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _)
      (show 1 ∈ Ico 1 (Nat.log p n + 2) by simp)
  have h : (n : ℝ) < ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast Nat.lt_div_mul_add hp.pos
  have h' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  exact le_trans (b := ((n / p : ℕ) : ℝ)) (by field_simp; linarith) (by exact_mod_cast hl)

private theorem ord_upper {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (n.factorial.factorization p : ℝ) ≤ (n : ℝ) / (p - 1 : ℝ) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [le_div_iff₀ (by linarith), ← Nat.cast_one (R := ℝ), ← Nat.cast_sub hp.one_le]
  exact_mod_cast (Nat.mul_le_mul_right (p - 1)
    (Nat.factorization_factorial_le_div_pred hp n)).trans (Nat.div_mul_le_self n _)

private theorem factor_cost {p : ℕ} (hp : p.Prime) :
    1 / (p : ℝ) ≤ -log (factor p) ∧ -log (factor p) ≤ 1 / (p - 1 : ℝ) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hf := factor_pos hp.two_le
  constructor
  · have := log_le_sub_one_of_pos hf
    unfold factor at *
    linarith
  · rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr hf)).trans (le_of_eq ?_)
    have h1 : 0 < (p : ℝ) - 1 := by linarith
    rw [sub_eq_iff_eq_add, inv_eq_iff_eq_inv]
    unfold factor
    field_simp
    ring

def cost (p : ℕ) := -log (factor p) * log (p : ℝ)
def S (n : ℕ) := ∑ p ∈ n.primesLE, cost p

private theorem term_error {p : ℕ} (hp : p.Prime) (n : ℕ) :
    |(n : ℝ) * cost p - (n.factorial.factorization p : ℝ) * log p| ≤
      log p + n * weight p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hl := log_nonneg h.le
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have he : (n : ℝ) * weight p =
      ((n : ℝ) / (p - 1 : ℝ) - n / p) * log p := by unfold weight; field_simp; ring
  have h1 := mul_le_mul_of_nonneg_left (factor_cost hp).1 (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_left (factor_cost hp).2 (Nat.cast_nonneg (α := ℝ) n)
  simp only [← mul_div_assoc, mul_one] at h1 h2
  rw [he, cost, ← mul_assoc, ← sub_mul, abs_mul, abs_of_nonneg hl,
    ← one_add_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [ord_upper hp n],
    by linarith [ord_lower hp n]⟩) hl

private theorem factorial_error {n : ℕ} (hn : 1 ≤ n) :
    |(n : ℝ) * S n - log (n.factorial : ℝ)| ≤ n * (3 * log 4) := by
  rw [S, log_factorial_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p hp =>
    term_error (Nat.prime_of_mem_primesLE hp) n).trans ?_)
  rw [sum_add_distrib, ← theta_eq_sum_primesLE_log, ← mul_sum]
  change theta n + n * W n ≤ _
  linarith [theta_le_log4_mul_x (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left (W_bound hn) (Nat.cast_nonneg (α := ℝ) n)]

def E (n : ℕ) := S n - log n
def B : ℝ := 3 * log 4 + 1

theorem B_pos : 0 < B := by unfold B; positivity

/-- A bounded-error first Mertens estimate with the Euler factor weight. -/
theorem first_mertens {n : ℕ} (hn : 1 ≤ n) : |E n| ≤ B := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have h := abs_le.mp (factorial_error hn)
  have hlo := le_sum_log_nat n
  have hhi := sum_log_le' (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  rw [sum_log_eq_log_factorial] at hlo
  rw [Nat.floor_natCast, sum_log_eq_log_factorial] at hhi
  rw [E, B, abs_le]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith

end PrimeGrid
end
