module
public import PrimeGrid.Chebyshev

/-!
# Convergence of the Mertens product times the logarithm

Adding E(n) / log n to log(P(n) log n) cancels the jump at a prime.
For n ≥ 2 the absolute increments are bounded by a constant times
1 / log n - 1 / log (n+1). The correction vanishes, so exponentiation
gives a strictly positive limit.
-/

@[expose] public section

open Finset Real Filter
open scoped Topology
noncomputable section
namespace PrimeGrid

theorem log_nat_pos {n : ℕ} (hn : 2 ≤ n) : 0 < log (n : ℝ) :=
  log_pos (by exact_mod_cast hn)

theorem log_nat_top : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

def L (n : ℕ) := P n * log n

theorem L_pos {n : ℕ} (hn : 2 ≤ n) : 0 < L n := mul_pos (P_pos n) (log_nat_pos hn)

/-- The boundary correction cancels the prime jump in discrete integration by parts. -/
private def Z (n : ℕ) := log (P n) + log (log n) + E n / log n

private theorem jump (n : ℕ) :
    S (n + 1) - S n = -(log (P (n + 1)) - log (P n)) * log (n + 1 : ℕ) := by
  unfold S P
  rw [prime_sum_step, log_prod (fun p hp => (factor_pos (Nat.two_le_of_mem_primesLE hp)).ne'),
      log_prod (fun p hp => (factor_pos (Nat.two_le_of_mem_primesLE hp)).ne'), prime_sum_step]
  split <;> simp [cost]

private theorem log_diff {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y - x) / y ≤ log y - log x ∧ log y - log x ≤ (y - x) / x := by
  have h₁ := log_le_sub_one_of_pos (div_pos hx hy)
  have h₂ := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at h₁
  rw [log_div hy.ne' hx.ne'] at h₂
  rw [sub_div, sub_div, div_self hy.ne', div_self hx.ne']
  constructor <;> linarith

private theorem log_remainder {x y : ℝ} (hx : 0 < x) (h : x ≤ y) (hd : y - x ≤ 1) :
    |log y - log x - (y - x) / y| ≤ 1 / x - 1 / y := by
  have hy := hx.trans_le h
  obtain ⟨h₁, h₂⟩ := log_diff hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  refine (sub_le_sub h₂ le_rfl).trans ?_
  field_simp
  nlinarith

private theorem Z_step {n : ℕ} (hn : 2 ≤ n) :
    |Z (n + 1) - Z n| ≤ (B + 1) * (1 / log n - 1 / log (n + 1 : ℕ)) := by
  let x := log (n : ℝ)
  let y := log (n + 1 : ℕ)
  have hp : (1 : ℝ) < n := by exact_mod_cast hn
  have hx : 0 < x := log_nat_pos hn
  have h : x ≤ y := log_le_log (by linarith) (by push_cast; linarith)
  have hy := hx.trans_le h
  have hd : y - x ≤ 1 := by
    have he := (log_diff (show (0 : ℝ) < n by linarith)
      (show (0 : ℝ) < (n + 1 : ℕ) by positivity)).2
    refine he.trans ?_
    push_cast
    rw [div_le_iff₀ (by linarith)]
    linarith
  have he : E (n + 1) = E n - (log (P (n + 1)) - log (P n)) * y - (y - x) := by
    unfold E x y
    linarith [jump n]
  have eq : Z (n + 1) - Z n =
      -E n * (1 / x - 1 / y) + (log y - log x - (y - x) / y) := by
    unfold Z
    rw [he]
    change log (P (n + 1)) + log y + _ / y - (log (P n) + log x + E n / x) = _
    field_simp
    ring
  rw [eq, add_one_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (log_remainder hx h hd))
  have hz := sub_nonneg.mpr (one_div_le_one_div_of_le hx h)
  rw [abs_mul, abs_neg, abs_of_nonneg hz]
  exact mul_le_mul_of_nonneg_right (first_mertens (by omega)) hz

private theorem Z_cauchy : CauchySeq Z := by
  refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
  obtain ⟨q, hq, he⟩ := ((eventually_ge_atTop (2 : ℕ)).and
    ((log_nat_top.const_div_atTop (B + 1)).eventually_lt_const hε)).exists
  refine ⟨q, fun r hr => ?_⟩
  have h : |Z r - Z q| ≤ (B + 1) * (1 / log q - 1 / log r) := by
    induction r, hr using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      refine (abs_sub_le _ (Z k) _).trans ((add_le_add (Z_step (hq.trans hk)) ih).trans ?_)
      exact le_of_eq (by ring)
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (h.trans ?_) he
  have := B_pos
  have := log_nat_pos (hq.trans hr)
  rw [mul_sub, mul_one_div]
  exact sub_le_self _ (by positivity)

/-- Mertens product asymptotic. No identification of the limit is needed. -/
theorem mertens : ∃ c : ℝ, 0 < c ∧ Tendsto L atTop (𝓝 c) := by
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete Z_cauchy
  have h0 : Tendsto (fun n : ℕ => E n / log n) atTop (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ (log_nat_top.const_div_atTop B))
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Function.comp_apply, abs_div, abs_of_pos (log_nat_pos hn)]
    exact div_le_div_of_nonneg_right (first_mertens (by omega)) (log_nat_pos hn).le
  refine ⟨exp z, exp_pos _, ?_⟩
  have he := (hz.sub h0).rexp
  rw [sub_zero] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  simp only [Z, add_sub_cancel_right, exp_add, exp_log (P_pos _), exp_log (log_nat_pos hn), L]

end PrimeGrid
end
