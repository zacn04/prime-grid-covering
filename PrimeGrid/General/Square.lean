module
public import PrimeGrid.General.Product

/-!
# Summable square weights with the post-deletion product
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

variable {s : ℝ} {q r p : ℕ}

def squareTerm (s : ℝ) (q p : ℕ) := 1 / (p:ℝ)^2 / V s q p

def squareSum (s : ℝ) (q r : ℕ) := ∑ p ∈ primes q r, squareTerm s q p

theorem square_nonneg (h : s ≤ q) (p : ℕ) : 0 ≤ squareTerm s q p :=
  div_nonneg (by positivity) (V_pos h p).le

theorem block_limit (hs : 0 ≤ s) {u v : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (huv : ∀ᶠ n in atTop, u n ≤ v n)
    (hl : Tendsto (fun n => log (u n) / log (v n)) atTop (𝓝 1)) :
    Tendsto (fun n => V s (u n) (v n)) atTop (𝓝 1) := by
  have hr : Tendsto (fun n => V s (u n) (v n) / logTarget s (u n) (v n)) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hu.eventually (mertens_uniform hs ε hε), huv] with n h hn
    rw [Real.dist_eq]
    exact h _ hn
  have ht := hr.mul (hl.rpow_const (p:=s) (Or.inr hs))
  rw [one_rpow, one_mul] at ht
  apply ht.congr'
  filter_upwards [hu.eventually (eventually_ge_atTop 2),huv] with n h hn
  exact div_mul_cancel₀ _ (logTarget_pos s h hn).ne'

theorem doubling (hs : 0 ≤ s) : Tendsto (fun q : ℕ => V s q (2*q)) atTop (𝓝 1) := by
  apply block_limit hs tendsto_id (.of_forall (fun n => by dsimp; omega))
  have hl := ((log_nat_top.const_div_atTop (log 2)).add_const 1).inv₀ (by norm_num)
  simp only [zero_add, inv_one] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop 2] with q hq
  dsimp
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by positivity)]
  rw [← div_self (log_nat_pos hq).ne', ← add_div, inv_div]

def squareConst := 12 * log 4

theorem squareConst_pos : 0 < squareConst := by unfold squareConst; positivity

private theorem square_short (hs : 0 ≤ s) (h : s ≤ q) (hq : 2 ≤ q)
    (hv : 2/3 ≤ V s q (2*q)) (hr : q ≤ r) (hr' : r ≤ 2*q) :
    squareSum s q r ≤ 3 * log 4 / scale q := by
  have hi : squareSum s q r ≤ (∑ p ∈ primes q r, 1/(p:ℝ)^2) / (2/3) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun p hp => div_le_div_of_nonneg_left (by positivity)
      (by norm_num) (hv.trans (V_anti hs h ((mem_primes.mp hp).2.1.trans hr')))
  apply (hi.trans (div_le_div_of_nonneg_right (inverse_square_bound hq hr)
    (by norm_num : (0:ℝ) ≤ 2/3))).trans
  exact le_of_eq (by ring)

private theorem square_split (s : ℝ) (hq : q ≤ 2*q) (hr : 2*q ≤ r) :
    squareSum s q r = squareSum s q (2*q) + squareSum s (2*q) r / V s q (2*q) := by
  unfold squareSum
  rw [prime_union hq hr, Finset.sum_union (prime_disjoint ..), Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [squareTerm, squareTerm, V_chain s hq (mem_primes.mp hp).1.le, mul_comm (V ..), ← div_div]

private theorem scale_double (hq : 2 ≤ q) : 2*scale q ≤ scale (2*q) := by
  unfold scale
  rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply log_le_log (by positivity)
  linarith [Nat.cast_nonneg (α:=ℝ) q]

theorem square_bound (hs : 0 ≤ s) : ∀ᶠ q : ℕ in atTop, ∀ r ≥ q,
    squareSum s q r ≤ squareConst / scale q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((doubling hs).eventually_const_le
    (by norm_num : (2:ℝ)/3 < 1))
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop N,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s)] with q hq hn h r hr
  suffices ∀ m : ℕ, ∀ u ≥ q, u ≤ r → r ≤ u+m → squareSum s u r ≤ squareConst / scale u from
    this r q le_rfl hr (by omega)
  intro m
  induction m with
  | zero =>
    intro u hu hur hm
    rw [squareSum, primes_empty (by omega : r ≤ u), Finset.sum_empty]
    exact div_nonneg squareConst_pos.le (scale_pos (hq.trans hu)).le
  | succ m ih =>
    intro u hu hur hm
    have ht := hq.trans hu
    have hsc := scale_pos ht
    have hsu := h.trans (Nat.cast_le.mpr hu)
    have hv := hN u (hn.trans hu)
    rcases le_total r (2*u) with hr'|hr'
    · apply (square_short hs hsu ht hv hur hr').trans
      exact div_le_div_of_nonneg_right (by unfold squareConst; nlinarith [log_pos (by norm_num : (1:ℝ) < 4)]) hsc.le
    rw [square_split s (by omega) hr']
    have htail := (ih (2*u) (by omega) hr' (by omega)).trans
      (div_le_div_of_nonneg_left squareConst_pos.le (by positivity) (scale_double ht))
    have he := (div_le_div_of_nonneg_right htail (V_pos hsu (2*u)).le).trans
      (div_le_div_of_nonneg_left (by have := squareConst_pos; positivity) (by norm_num) hv)
    apply (add_le_add (square_short hs hsu ht hv (by omega) le_rfl) he).trans
    unfold squareConst
    exact le_of_eq (by ring)

def tailTerm (q : ℕ) (f : ℕ → ℝ) (p : ℕ) : ℝ :=
  if q < p ∧ p.Prime then f p else 0

theorem prime_series {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ p, q < p → p.Prime → 0 ≤ f p) (hh : ∀ r ≥ q, ∑ p ∈ primes q r, f p ≤ C) :
    Summable (tailTerm q f) ∧ ∑' p, tailTerm q f p ≤ C := by
  have hn : 0 ≤ tailTerm q f := by
    intro p
    simp only [tailTerm, Pi.zero_apply]
    split
    · exact hf _ (by tauto) (by tauto)
    · exact le_rfl
  have hu (S : Finset ℕ) : ∑ p ∈ S, tailTerm q f p ≤ C := by
    unfold tailTerm
    rw [← Finset.sum_filter]
    apply le_trans _ (hh (max q (S.sup id)) (le_max_left ..))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hm,h,hh⟩ := Finset.mem_filter.mp hp
      exact mem_primes.mpr ⟨h,le_trans (Finset.le_sup (f:=id) hm) (le_max_right ..),hh⟩
    · exact fun p hp _ => hf p (mem_primes.mp hp).1 (mem_primes.mp hp).2.2
  exact ⟨summable_of_sum_le hn hu, Real.tsum_le_of_sum_le hn hu⟩

theorem square_series (hs : 0 ≤ s) :
    ∀ᶠ q : ℕ in atTop, Summable (tailTerm q (squareTerm s q)) ∧
      ∑' p, tailTerm q (squareTerm s q) p ≤ squareConst / scale q := by
  filter_upwards [square_bound hs,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop s)] with q hh h
  exact prime_series (fun _ _ _ => square_nonneg h _) hh

end PrimeGrid.General
end
