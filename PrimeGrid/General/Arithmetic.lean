module
public import PrimeGrid.General.Slow
public import PrimeGrid.General.Components

/-!
# Uniform absolute drift estimate
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

variable {q r p : ℕ} {c : ℝ}

def countConst := log 4 + 1

theorem countConst_pos : 0 < countConst := by unfold countConst; positivity

def countOK (p : ℕ) : Prop := (p.primeCounting : ℝ) ≤ countConst * p / log p

theorem count_eventually : ∀ᶠ p : ℕ in atTop, countOK p := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ) < 1))] with p hp
  simpa [countOK, countConst] using hp

def growth (c : ℝ) (q p : ℕ) : ℝ := (log p / log q) ^ beta c

theorem growth_eq (c : ℝ) (hq : 2 ≤ q) (hp : q ≤ p) :
    growth c q p = logTarget (k c) q p / logTarget (2*c) q p := by
  have hl := div_pos (log_nat_pos hq) (log_nat_pos (hq.trans hp))
  rw [growth, beta, logTarget, logTarget, ← Real.rpow_sub hl,
    show (k c : ℝ) - 2*c = -(2*c-k c) by ring, Real.rpow_neg hl.le,
    ← Real.inv_rpow hl.le, inv_div]

/-- The numerator of this ratio omits p. Its denominator includes p. -/
theorem ratio_comparison (h : Ready c q) (hs : 2*c ≤ q)
    (hv : Comparison (2*c) q) (hp : p ∈ primes q r) :
    growth c q p / 4 ≤ V (k c) q (p-1) / V (2*c) q p ∧
    V (k c) q (p-1) / V (2*c) q p ≤ 8 * growth c q p := by
  obtain ⟨hqp,_,hpr⟩ := mem_primes.mp hp
  have ht := h.2.2.2 p hqp.le
  have hu := hv p hqp.le
  have h₁ := logTarget_pos (k c) h.1 hqp.le
  have h₂ := logTarget_pos (2*c) h.1 hqp.le
  have hf := fac_half (h.2.2.1.trans (Nat.cast_le.mpr hqp.le)) hpr.pos
  have hl : fac (k c) p ≤ 1 := sub_le_self _ (by positivity)
  have he := V_step (k c) hpr hqp
  have hk := ready_V_pos h (p-1)
  have hp' := V_pos hs p
  rw [growth_eq c h.1 hqp.le]
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) hp']
    have ht' : logTarget (k c) q p ≤ 2*V (k c) q (p-1) := by
      nlinarith [ht.1, mul_le_mul_of_nonneg_left hl hk.le]
    nlinarith [mul_le_mul ht' hu.2 hp'.le (by positivity)]
  · rw [← mul_div_assoc, div_le_div_iff₀ hp' h₂]
    have ht' : V (k c) q (p-1) ≤ 4*logTarget (k c) q p := by
      nlinarith [ht.2, mul_le_mul_of_nonneg_left hf hk.le]
    nlinarith [mul_le_mul ht' (show logTarget (2*c) q p ≤ 2*V (2*c) q p by linarith [hu.1])
      h₂.le (by positivity)]

def labelWeight (c : ℝ) := 8 * countConst * labels c

theorem labelWeight_pos (c : ℝ) : 0 < labelWeight c :=
  mul_pos (mul_pos (by norm_num) countConst_pos) (labels_pos _)

theorem envelope_point (h : Ready c q) (hs : 2*c ≤ q) (hv : Comparison (2*c) q)
    (hp : p ∈ primes q r) (hπ : countOK p) :
    envelope c q p / V (2*c) q p ≤
      (edge c+1) * squareTerm (2*c) q p +
      labelWeight c * (slow (beta c) p / log q ^ beta c) := by
  have hl := log_nat_pos h.1
  have ht := log_nat_pos (mem_primes.mp hp).2.2.two_le
  have hp' := (mem_primes.mp hp).2.2.pos
  have ha := (ratio_comparison h hs hv hp).2
  have hb := Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.sub_le p 1)) |>.trans hπ
  have hg := labels_pos c
  have hm := div_pos (ready_V_pos h (p-1)) (V_pos hs p)
  have hh := mul_le_mul hb ha hm.le ((Nat.cast_nonneg _).trans hb)
  have he : envelope c q p / V (2*c) q p =
      (edge c+1) * squareTerm (2*c) q p + labels c / p^2 *
      ((p-1).primeCounting * (V (k c) q (p-1) / V (2*c) q p)) := by
    unfold envelope squareTerm
    ring
  rw [he]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ labels c / p^2)).trans
  unfold growth labelWeight slow
  rw [Real.div_rpow ht.le hl.le, Real.rpow_sub_one ht.ne']
  exact le_of_eq (by field_simp)

def driftConst (c : ℝ) :=
  (edge c + 1) * squareConst + labelWeight c * slowConst (beta c)

theorem driftConst_pos (hc : 0 < c) : 0 < driftConst c := by
  have := edge_pos hc
  have := squareConst_pos
  have := labelWeight_pos c
  have := B_pos
  have := sub_pos.mpr (beta_lt c)
  unfold driftConst slowConst
  positivity


def driftSum (c : ℝ) (q r : ℕ) := ∑ p ∈ primes q r, envelope c q p / V (2*c) q p

theorem envelope_nonneg (hc : 0 < c) (h : Ready c q) (p : ℕ) :
    0 ≤ envelope c q p := by
  have := edge_pos hc
  have := labels_pos c
  have := ready_V_pos h (p-1)
  unfold envelope
  positivity

theorem drift_sum_bound (hc : 0 < c) :
    ∀ᶠ q : ℕ in atTop, ∀ r ≥ q, driftSum c q r ≤ driftConst c / log q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp count_eventually
  have hs : 0 ≤ 2*c := by positivity
  filter_upwards [ready c, comparison hs, square_bound hs, eventually_ge_atTop N,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*c))] with q h hv hw hn hq r hr
  have hl := log_nat_pos h.1
  have he := edge_pos hc
  apply (Finset.sum_le_sum (fun p hp => envelope_point h hq hv hp
    (hN p (hn.trans (mem_primes.mp hp).1.le)))).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]
  have hh : scale q ≥ log q := le_mul_of_one_le_left hl.le
    (by exact_mod_cast (show 1 ≤ q by have := h.1; omega))
  have ht := (hw r hr).trans (div_le_div_of_nonneg_left squareConst_pos.le hl hh)
  apply (add_le_add (mul_le_mul_of_nonneg_left ht (show 0 ≤ edge c+1 by positivity))
    (mul_le_mul_of_nonneg_left (slow_bound (beta_lt c) h.1 h.2.1 hr)
      (labelWeight_pos c).le)).trans
  unfold driftConst
  exact le_of_eq (by ring)

theorem drift_series (hc : 0 < c) :
    ∀ᶠ q : ℕ in atTop,
      Summable (tailTerm q (fun p => envelope c q p / V (2*c) q p)) ∧
      ∑' p, tailTerm q (fun p => envelope c q p / V (2*c) q p) p ≤ driftConst c / log q := by
  filter_upwards [ready c, drift_sum_bound hc,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*c))] with q h hw hq
  exact prime_series (fun p _ _ => div_nonneg (envelope_nonneg hc h p) (V_pos hq p).le) hw

/-- A common eventual range for the deterministic input estimates. -/
def Good (c : ℝ) (q : ℕ) : Prop :=
  Ready c q ∧ 2*(2*c) ≤ q ∧
  (∀ r ≥ q, squareSum (2*c) q r ≤ squareConst / scale q) ∧
  (∀ r ≥ q, driftSum c q r ≤ driftConst c / log q) ∧
  driftConst c / log q ≤ 1

theorem good (hc : 0 < c) : ∀ᶠ q : ℕ in atTop, Good c q := by
  filter_upwards [ready c, tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(2*c))),
    square_bound (show 0 ≤ 2*c by positivity), drift_sum_bound hc,
    (log_nat_top.const_div_atTop (driftConst c)).eventually_le_const zero_lt_one] with
    q h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

theorem Good.large (h : Good c q) : 2*c ≤ q := by
  have := h.2.1
  linarith [Nat.cast_nonneg (α:=ℝ) q]

end PrimeGrid.General
end
