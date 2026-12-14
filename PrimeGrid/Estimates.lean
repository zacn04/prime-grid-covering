module
public import PrimeGrid.Mertens

/-!
# Uniform arithmetic estimates for prime windows

Convergence of L to a positive limit controls L(q) / L(p) simultaneously
for p ≥ q. The weighted tail from `weight_tail` supplies the factor 1/q.
The lower cutoff alone determines when the bounds apply.
-/

@[expose] public section

open Finset Real Filter
open scoped Topology
noncomputable section
namespace PrimeGrid

def AP (q r : ℕ) :=
  ∑ p ∈ primes q r, 1 / ((p : ℝ) * (p - 1 : ℝ) * VP q p)
def bP (q r : ℕ) :=
  ∑ p ∈ primes q r, 1 / (2 * (p : ℝ) ^ 2 * VP q p)

def scale (q : ℕ) := (q : ℝ) * log q
def K : ℝ := 8 * log 4
def C : ℝ := 18 * K

theorem K_pos : 0 < K := by unfold K; positivity
theorem C_pos : 0 < C := by have := K_pos; unfold C; positivity

theorem scale_pos {q : ℕ} (hq : 2 ≤ q) : 0 < scale q :=
  mul_pos (by positivity) (log_nat_pos hq)

theorem bP_nonneg (q r : ℕ) : 0 ≤ bP q r :=
  sum_nonneg fun p _ => by have := VP_pos q p; positivity

theorem bP_le (q r : ℕ) : bP q r ≤ AP q r / 2 := by
  rw [AP, Finset.sum_div]
  refine sum_le_sum fun p hp => ?_
  have h : (1 : ℝ) < p := by exact_mod_cast (mem_primes.mp hp).2.2.one_lt
  have hv := VP_pos q p
  have h1 : 0 < (p : ℝ) - 1 := by linarith
  field_simp
  linarith

theorem VP_ratio {q r : ℕ} (hq : 2 ≤ q) (hr : q ≤ r) :
    VP q r / (log q / log r) = L r / L q := by
  rw [VP_eq hr, L, L]
  have := P_pos q
  have := log_nat_pos hq
  have := log_nat_pos (hq.trans hr)
  field_simp

theorem ratio_bound : ∀ᶠ q : ℕ in atTop, ∀ p ≥ q, L q ≤ 4 * L p := by
  obtain ⟨c, hc, h⟩ := mertens
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((h.eventually_lt_const (show c < 2 * c by linarith)).and
      (h.eventually_const_lt (show c / 2 < c by linarith)))
  filter_upwards [eventually_ge_atTop N] with q hq p hp
  linarith [(hN q hq).1, (hN p (hq.trans hp)).2]

private theorem A_term {q p : ℕ} (hq : 2 ≤ q) (hp : q < p) (h : L q ≤ 4 * L p) :
    1 / ((p : ℝ) * (p - 1 : ℝ) * VP q p) ≤ (4 / log q) * weight p := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have h2 : 0 < (p : ℝ) - 1 := by linarith
  have := P_pos q
  have := P_pos p
  have := log_nat_pos hq
  rw [VP_eq hp.le, weight]
  field_simp
  unfold L at h
  linarith

theorem AP_bound : ∀ᶠ q : ℕ in atTop, ∀ r ≥ q, AP q r ≤ K / scale q := by
  filter_upwards [ratio_bound, eventually_ge_atTop 2] with q h hq r hr
  have hl := log_nat_pos hq
  have hw := weight_tail (show 1 ≤ q by omega) hr
  refine (sum_le_sum fun p hp => A_term hq (mem_primes.mp hp).1
    (h p (mem_primes.mp hp).1.le)).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans (le_of_eq ?_)
  unfold K scale
  ring

theorem arithmetic_bound : ∃ k : ℝ, 0 < k ∧ ∃ N : ℕ, 2 ≤ N ∧
    ∀ q ≥ N, ∀ r ≥ q, bP q r ≤ AP q r / 2 ∧ AP q r ≤ k / ((q : ℝ) * log q) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (AP_bound.and (eventually_ge_atTop 2))
  exact ⟨K, K_pos, N, (hN N le_rfl).2, fun q hq r hr => ⟨bP_le q r, (hN q hq).1 r hr⟩⟩

theorem scale_ge : ∀ᶠ q : ℕ in atTop, (q : ℝ) ≤ scale q := by
  filter_upwards [log_nat_top.eventually (eventually_ge_atTop 1)] with q h
  exact le_mul_of_one_le_right (by positivity) h

theorem rhs_bound : ∀ᶠ q : ℕ in atTop, ∀ r ≥ q,
    8 * (1 + bP q r) * AP q r + 2 * bP q r ^ 2 ≤ C / scale q := by
  filter_upwards [AP_bound, scale_ge, eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop K)]
    with q ha hq h2 hk r hr
  have hA := ha r hr
  have h1 := (div_le_one (scale_pos h2)).2 (hk.trans hq)
  have h0 := bP_nonneg q r
  have hb := bP_le q r
  rw [C, mul_div_assoc]
  nlinarith [mul_nonneg h0 (show 0 ≤ AP q r by linarith),
    mul_nonneg (show 0 ≤ 1 - bP q r by linarith) (show 0 ≤ AP q r by linarith),
    mul_nonneg (show 0 ≤ 1 - bP q r by linarith) h0]

end PrimeGrid
end
