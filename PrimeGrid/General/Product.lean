module
public import PrimeGrid.Asymptotic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mertens comparison for fixed nonnegative exponents
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

def fac (s : ℝ) (p : ℕ) := 1 - s/p
def V (s : ℝ) (q r : ℕ) := ∏ p ∈ primes q r, fac s p
def logTarget (s : ℝ) (q r : ℕ) : ℝ := (log q / log r) ^ s

variable {s : ℝ} {q r p : ℕ}

theorem fac_pos (hs : s < p) (hp : 0 < p) : 0 < fac s p := by
  rw [fac, sub_pos, div_lt_iff₀ (by positivity : 0 < (p:ℝ)), one_mul]
  exact hs

theorem fac_half (hs : 2*s ≤ p) (hp : 0 < p) : 1/2 ≤ fac s p := by
  have h : s/p ≤ 1/2 := by rw [div_le_iff₀ (by positivity : 0 < (p:ℝ))]; linarith
  unfold fac
  linarith

theorem V_pos (h : s ≤ q) (r : ℕ) : 0 < V s q r :=
  Finset.prod_pos fun _ hp =>
    fac_pos (h.trans_lt (Nat.cast_lt.mpr (mem_primes.mp hp).1)) (mem_primes.mp hp).2.2.pos

theorem V_le_one (hs : 0 ≤ s) (h : s ≤ q) (r : ℕ) : V s q r ≤ 1 :=
  Finset.prod_le_one₀ (fun _ hp => (fac_pos (h.trans_lt (Nat.cast_lt.mpr
    (mem_primes.mp hp).1)) (mem_primes.mp hp).2.2.pos).le)
    (fun _ _ => sub_le_self 1 (by positivity))

@[simp] theorem V_empty (s : ℝ) (hr : r ≤ q) : V s q r = 1 :=
  by simp [V, primes_empty hr]

theorem prime_union {u : ℕ} (hq : q ≤ u) (hr : u ≤ r) :
    primes q r = primes q u ∪ primes u r := by
  ext p
  simp only [mem_primes, Finset.mem_union]
  grind

theorem prime_disjoint (q u r : ℕ) : Disjoint (primes q u) (primes u r) := by
  apply Finset.disjoint_left.mpr
  exact fun _ h h' => (mem_primes.mp h').1.not_ge (mem_primes.mp h).2.1

theorem V_chain (s : ℝ) {u : ℕ} (hq : q ≤ u) (hr : u ≤ r) :
    V s q r = V s q u * V s u r := by
  rw [V, prime_union hq hr, Finset.prod_union (prime_disjoint ..)]
  rfl

theorem V_step (s : ℝ) (hp : p.Prime) (h : q < p) :
    V s q p = V s q (p-1) * fac s p := by
  rw [V_chain s (show q ≤ p-1 by omega) (Nat.sub_le _ _)]
  have he : primes (p-1) p = {p} := by
    ext n
    simp only [mem_primes, Finset.mem_singleton]
    grind
  simp [V, he]

theorem log_fac_error (hs : 2*s ≤ p) (hp : 0 < p) :
    |log (fac s p) + s/p| ≤ 2*s^2/p^2 := by
  have hl := fac_half hs hp
  have hf : 0 < fac s p := by linarith
  have hi := log_le_sub_one_of_pos (inv_pos.mpr hf)
  rw [log_inv] at hi
  have hu := log_le_sub_one_of_pos hf
  rw [abs_of_nonpos (by unfold fac at hu ⊢; linarith)]
  have he : (fac s p)⁻¹ - 1 - s/p = (s/p)^2 / fac s p := by
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]
    field_simp
    unfold fac
    field_simp
    ring
  calc
    _ ≤ (fac s p)⁻¹ - 1 - s/p := by linarith
    _ = _ := he
    _ ≤ (s/p)^2 / (1/2) := div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hl
    _ = _ := by rw [div_pow]; ring

def logCost (s : ℝ) := 2*s^2+2*s

theorem logCost_nonneg (hs : 0 ≤ s) : 0 ≤ logCost s := by unfold logCost; positivity

theorem log_relative_error (hs : 0 ≤ s) (hs' : 2*s ≤ p) (hp : 2 ≤ p) :
    |log (fac s p) - s * log (factor p)| ≤ logCost s/p^2 := by
  have h1 : (2:ℝ)*1 ≤ p := by rw [mul_one]; exact_mod_cast hp
  have h := log_fac_error (s := 1) h1 (by omega)
  have he : log (fac s p) - s * log (factor p) =
      log (fac s p) + s/p - s * (log (fac 1 p) + 1/p) := by
    unfold factor fac
    ring
  rw [he]
  apply (abs_sub ..).trans
  rw [abs_mul, abs_of_nonneg hs]
  apply (add_le_add (log_fac_error hs' (by omega)) (mul_le_mul_of_nonneg_left h hs)).trans
  unfold logCost
  exact le_of_eq (by ring)


theorem inverse_square_bound (hq : 2 ≤ q) (hr : q ≤ r) :
    ∑ p ∈ primes q r, 1/(p:ℝ)^2 ≤ 2 * log 4 / scale q := by
  have hlog := log_nat_pos hq
  rw [scale, mul_comm (q:ℝ), ← div_div]
  rw [div_right_comm, le_div_iff₀ hlog, Finset.sum_mul]
  apply le_trans _ (weight_tail (by omega) hr)
  refine Finset.sum_le_sum fun p hp => ?_
  have ht : (1:ℝ) < q := by exact_mod_cast hq
  have hl : (q:ℝ) < p := Nat.cast_lt.mpr (mem_primes.mp hp).1
  have hp' : 0 < (p:ℝ)-1 := by linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  unfold weight
  field_simp
  nlinarith [log_le_log (by linarith) hl.le]

theorem log_comparison (hs : 0 ≤ s) (hq : 2 ≤ q) (h : 2*s ≤ q) (hr : q ≤ r) :
    |log (V s q r / VP q r ^ s)| ≤ logCost s * (2*log 4 / scale q) := by
  have hq' : s ≤ q := by linarith
  rw [log_div (V_pos hq' _).ne' (rpow_pos_of_pos (VP_pos q r) _).ne',
    log_rpow (VP_pos q r), V, VP,
    log_prod (fun _ hp => (fac_pos (hq'.trans_lt (Nat.cast_lt.mpr (mem_primes.mp hp).1))
      (mem_primes.mp hp).2.2.pos).ne'),
    log_prod (fun _ hp => (factor_pos (mem_primes.mp hp).2.2.two_le).ne'),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inverse_square_bound hq hr) (logCost_nonneg hs))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [mul_one_div]
  exact log_relative_error hs (h.trans (Nat.cast_le.mpr (mem_primes.mp hp).1.le))
    (mem_primes.mp hp).2.2.two_le

theorem scale_top : Tendsto scale atTop atTop :=
  tendsto_atTop_mono' atTop scale_ge tendsto_natCast_atTop_atTop

theorem correction_uniform (hs : 0 ≤ s) :
    UniformTail (fun q r => V s q r / VP q r ^ s) := by
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp
    (continuous_exp.continuousAt (x:=0)) ε hε
  have ht := (scale_top.const_div_atTop (logCost s * (2*log 4))).eventually_lt_const hδ
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*s)), ht] with q hq h hlt r hr
  have hh := log_comparison hs hq h hr
  rw [← mul_div_assoc] at hh
  have hpos := div_pos (V_pos (show s ≤ q by linarith) r) (rpow_pos_of_pos (VP_pos q r) s)
  have hx := hc (x := log (V s q r / VP q r ^ s)) (by
    rw [Real.dist_eq, sub_zero]
    exact hh.trans_lt hlt)
  rwa [Real.dist_eq, exp_zero, exp_log hpos] at hx

theorem uniform_power {α : Type} [LinearOrder α] {f : α → α → ℝ}
    (hf : UniformTail f) (s : ℝ) : UniformTail (fun q r => (f q r) ^ s) := by
  intro ε hε
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp
    (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)) ε hε
  filter_upwards [hf δ hδ] with q hq r hr
  simpa only [Real.dist_eq, one_rpow] using hc (x:=f q r) (by rw [Real.dist_eq]; exact hq r hr)

/-- Generalized Mertens with a relative error uniform in the whole upper tail. -/
theorem mertens_uniform (hs : 0 ≤ s) :
    UniformTail (fun q r => V s q r / logTarget s q r) := by
  intro ε hε
  have hu := uniform_mul (correction_uniform hs) (uniform_power VP_log_uniform s)
  filter_upwards [hu ε hε, eventually_ge_atTop 2] with q h hq r hr
  have hh := h r hr
  rw [Real.div_rpow (VP_pos q r).le (div_pos (log_nat_pos hq)
    (log_nat_pos (hq.trans hr))).le, div_mul_div_cancel₀
    (rpow_pos_of_pos (VP_pos q r) s).ne'] at hh
  exact hh

theorem logTarget_pos (s : ℝ) (hq : 2 ≤ q) (hr : q ≤ r) : 0 < logTarget s q r :=
  rpow_pos_of_pos (div_pos (log_nat_pos hq) (log_nat_pos (hq.trans hr))) _

def Comparison (s : ℝ) (q : ℕ) : Prop :=
  ∀ r ≥ q, logTarget s q r / 2 ≤ V s q r ∧ V s q r ≤ 2 * logTarget s q r

theorem comparison (hs : 0 ≤ s) : ∀ᶠ q in atTop, Comparison s q := by
  filter_upwards [mertens_uniform hs (1/2) (by norm_num), eventually_ge_atTop 2] with q h hq r hr
  have h₀ := logTarget_pos s hq hr
  obtain ⟨hl,hu⟩ := abs_lt.mp (h r hr)
  have hl' : (1:ℝ)/2 < V s q r / logTarget s q r := by linarith
  have hu' : V s q r / logTarget s q r < 2 := by linarith
  exact ⟨by linarith [(lt_div_iff₀ h₀).mp hl'], ((div_lt_iff₀ h₀).mp hu').le⟩

theorem inv_V_bound (hq : 2 ≤ q) (h : Comparison s q) (hr : q ≤ r) :
    (V s q r)⁻¹ ≤ 2 * (log r / log q) ^ s := by
  have hl := logTarget_pos s hq hr
  have he := one_div_le_one_div_of_le (half_pos hl) (h r hr).1
  rw [one_div, one_div, inv_div, div_eq_mul_inv 2, logTarget, ← Real.inv_rpow
    (div_pos (log_nat_pos hq) (log_nat_pos (hq.trans hr))).le, inv_div] at he
  exact he

theorem V_anti (hs : 0 ≤ s) (h : s ≤ q) {u : ℕ} (hu : u ≤ r) :
    V s q r ≤ V s q u := by
  rcases le_total q u with hq|hq
  · rw [V_chain s hq hu]
    exact mul_le_of_le_one_right (V_pos h _).le (V_le_one hs (h.trans (Nat.cast_le.mpr hq)) _)
  · rw [V_empty s hq]
    exact V_le_one hs h r

theorem V_mono (hs : 0 ≤ s) (h : s ≤ q) {u : ℕ} (hu : q ≤ u) (r : ℕ) :
    V s q r ≤ V s u r := by
  rcases le_total u r with hr|hr
  · rw [V_chain s hu hr]
    exact mul_le_of_le_one_left (V_pos (h.trans (Nat.cast_le.mpr hu)) r).le
      (V_le_one hs h u)
  · rw [V_empty s hr]
    exact V_le_one hs h r

end PrimeGrid.General
end
