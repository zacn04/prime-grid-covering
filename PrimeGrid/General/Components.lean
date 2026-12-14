module
public import PrimeGrid.General.Exposure

/-!
# Expected number of components and expected one-step drift
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

open Function
variable {n : ℕ} {d : Fin n → ℕ} {S : Finset (Fin n)}
variable {c : ℝ} {q r p : ℕ}

def prefixSet (c : ℝ) (S : Finset (Fin n)) (w : Sample d) :=
  Icc (0:ℝ) 1 \ deleted c S d (values w)

def Ready (c : ℝ) (q : ℕ) : Prop :=
  2 ≤ q ∧ 1 ≤ log q ∧ 2*(k c : ℝ) ≤ q ∧ Comparison (k c) q

theorem ready (c : ℝ) : ∀ᶠ q in atTop, Ready c q := by
  filter_upwards [eventually_ge_atTop 2, log_nat_top.eventually (eventually_ge_atTop 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2*(k c : ℝ))),
    comparison (s:=(k c:ℝ)) (by positivity)] with q h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem ready_V_pos (h : Ready c q) (r : ℕ) : 0 < V (k c) q r :=
  V_pos (by have := h.2.2.1; have := Nat.cast_nonneg (α:=ℝ) (k c); linarith) r

theorem prefix_few (hc : 0 < c) (hd : ∀ i, 2 ≤ d i) (S : Finset (Fin n)) (w : Sample d) :
    Few (prefixSet c S w) (components (prefixSet c S w)) :=
  (few_marks hc (fun i _ => lt_of_lt_of_le (by decide) (hd i)) (values w)).attained

theorem measurable_prefix (c : ℝ) (S : Finset (Fin n)) (w : Sample d) :
    MeasurableSet (prefixSet c S w) :=
  measurableSet_Icc.diff (deleted_closed ..).measurableSet

theorem exposed_mean (hc : 0 < c) (hb : 0 < beta c) (h : Ready c q)
    (hd : ∀ i, 2 ≤ d i) (hm : Function.Injective d) (he : S.image d = primes q r)
    {i : Fin n} (hi : i ∈ S) (t : ℝ) :
    (𝔼 w : Sample d, exposedFlag c t S i w) ≤ 4 * V (k c) q r * gridBudget c t := by
  have hp := hd i
  have : NeZero (d i) := ⟨by omega⟩
  rw [← resample i]
  unfold avg
  rw [Finset.expect_comm]
  apply (Finset.expect_le_expect (fun a _ => exposed_conditional hb h.1 h.2.2.1
    h.2.2.2 hd hm he hi a t)).trans
  rw [← Finset.mul_expect, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (grid_average hc h.1 h.2.1 (by omega) t)
    (mul_nonneg (by norm_num) (ready_V_pos h r).le)

theorem marks_mean (hc : 0 < c) (hb : 0 < beta c) (h : Ready c q)
    (hd : ∀ i, 2 ≤ d i) (hm : Function.Injective d) (he : S.image d = primes q r) (t : ℝ) :
    (𝔼 w : Sample d, ((marks c t S d (values w)).card : ℝ)) ≤
      r.primeCounting * (4 * V (k c) q r * gridBudget c t) := by
  classical
  have hc' : S.card ≤ r.primeCounting := by
    rw [← Finset.card_image_of_injective _ hm, he, ← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card Finset.sdiff_subset
  have heq (w : Sample d) : ((marks c t S d (values w)).card : ℝ) =
      ∑ i ∈ S, exposedFlag c t S i w := by
    simp only [exposedFlag, Finset.sum_boole, marks, values]
  simp_rw [heq]
  rw [Finset.expect_sum_comm]
  apply (Finset.sum_le_sum fun i hi => exposed_mean hc hb h hd hm he hi t).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  have := ready_V_pos h r
  have := gridBudget_pos c t
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc') (by positivity)

def labels (c : ℝ) := 4 * (gridBudget c c + gridBudget c (-c))

theorem labels_pos (c : ℝ) : 0 < labels c :=
  mul_pos (by norm_num) (add_pos (gridBudget_pos ..) (gridBudget_pos ..))

theorem expected_components (hc : 0 < c) (hb : 0 < beta c) (h : Ready c q)
    (hd : ∀ i, 2 ≤ d i) (hm : Function.Injective d) (he : S.image d = primes q r) :
    (𝔼 w : Sample d, (components (prefixSet c S w) : ℝ)) ≤
      1 + labels c * r.primeCounting * V (k c) q r := by
  have : Nonempty (Sample d) := sample_nonempty hd
  have hf (w : Sample d) : (components (prefixSet c S w) : ℝ) ≤
      (marks c c S d (values w)).card + (marks c (-c) S d (values w)).card + (1:ℝ) := by
    exact_mod_cast component_bound (S:=S) hc (fun i _ => lt_of_lt_of_le (by decide) (hd i)) (values w)
  apply (Finset.expect_le_expect fun w _ => hf w).trans
  rw [Finset.expect_add_distrib, Finset.expect_add_distrib, Fintype.expect_const]
  apply (add_le_add (add_le_add (marks_mean hc hb h hd hm he c)
    (marks_mean hc hb h hd hm he (-c))) le_rfl).trans
  unfold labels
  exact le_of_eq (by ring)

theorem prefix_drift (hc : 0 < c) (hp : 0 < p) (hd : ∀ i, 2 ≤ d i) (S : Finset (Fin n))
    (w : Sample d) :
    |drift c (prefixSet c S w) p| ≤
      (edge c + components (prefixSet c S w) * osc c)/p^2 :=
  drift_bound hc hp sdiff_subset (measurable_prefix ..) (prefix_few hc hd S w)

theorem drift_integer (hc : 0 < c) (hb : beta c = 0) (hp : 0 < p)
    (hd : ∀ i, 2 ≤ d i) (S : Finset (Fin n)) (w : Sample d) :
    |drift c (prefixSet c S w) p| ≤ edge c/p^2 := by
  simpa [osc, hb] using prefix_drift hc hp hd S w

def envelope (c : ℝ) (q p : ℕ) :=
  (edge c + 1 + labels c * (p-1).primeCounting * V (k c) q (p-1)) / p^2

theorem expected_drift (hc : 0 < c) (hp : 0 < p) (h : Ready c q)
    (hd : ∀ i, 2 ≤ d i) (hm : Function.Injective d) (he : S.image d = primes q (p-1)) :
    (𝔼 w : Sample d, |drift c (prefixSet c S w) p|) ≤ envelope c q p := by
  have : Nonempty (Sample d) := sample_nonempty hd
  have hl := labels_pos c
  have hv := ready_V_pos h (p-1)
  rcases (beta_nonneg hc).eq_or_lt with hb|hb
  · apply (Finset.expect_le_expect (fun w _ => drift_integer hc hb.symm hp hd S w)).trans
    rw [Fintype.expect_const, envelope]
    exact div_le_div_of_nonneg_right (le_trans (by linarith : edge c ≤ edge c + 1)
      (le_add_of_nonneg_right (by positivity))) (by positivity)
  · apply (Finset.expect_le_expect (fun w _ => prefix_drift hc hp hd S w)).trans
    simp only [← Finset.expect_div, Finset.expect_add_distrib, Fintype.expect_const,
      osc, hb.ne', ↓reduceIte, mul_one, envelope, add_assoc]
    exact div_le_div_of_nonneg_right (add_le_add le_rfl
      (expected_components hc hb h hd hm he)) (by positivity)

end PrimeGrid.General
end
