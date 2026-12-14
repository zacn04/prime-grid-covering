module
public import PrimeGrid.Asymptotic

/-!
# Real cutoffs

Real windows use direct inequalities on the primes. Their survivor sets
and products reduce exactly by flooring. The logarithmic correction
converges uniformly in pairs. The real supremum equals the natural one
at the floored lower cutoff, which also proves its measurability.
-/

@[expose] public section

open Filter MeasureTheory Real
open scoped Topology ENNReal
noncomputable section
namespace PrimeGrid

/-- Direct real inequalities, with a finite enumeration up to the upper bound. -/
def realPrimes (q r : ℝ) : Finset ℕ :=
  (Finset.range (⌊r⌋₊ + 1)).filter fun p => q < p ∧ (p : ℝ) ≤ r ∧ p.Prime

theorem mem_realPrimes {q r : ℝ} {p : ℕ} :
    p ∈ realPrimes q r ↔ q < (p : ℝ) ∧ (p : ℝ) ≤ r ∧ p.Prime := by
  rw [realPrimes, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.1), h⟩⟩

def realU (q r : ℝ) (w : Ω) : Set ℝ :=
  Set.Icc 0 1 \ ⋃ p ∈ realPrimes q r, cell p (numerator w p)
def realF (q r : ℝ) (w : Ω) := volume.real (realU q r w)
def realV (q r : ℝ) := ∏ p ∈ realPrimes q r, factor p

theorem realU_finite (q r : ℝ) (w : Ω) : volume (realU q r w) ≠ ∞ :=
  finite_unit Set.sdiff_subset

theorem realV_pos (q r : ℝ) : 0 < realV q r :=
  Finset.prod_pos fun _ hp => factor_pos (mem_realPrimes.mp hp).2.2.two_le

theorem floor_primes {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    realPrimes q r = primes ⌊q⌋₊ ⌊r⌋₊ := by
  ext p
  rw [mem_realPrimes, mem_primes, Nat.floor_lt hq, Nat.le_floor_iff hr]

theorem floor_U {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (w : Ω) :
    realU q r w = UP ⌊q⌋₊ ⌊r⌋₊ w := by rw [realU, floor_primes hq hr, UP]

theorem floor_F {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (w : Ω) :
    realF q r w = FP ⌊q⌋₊ ⌊r⌋₊ w := congrArg volume.real (floor_U hq hr w)

theorem floor_V {q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) :
    realV q r = VP ⌊q⌋₊ ⌊r⌋₊ := by rw [realV, floor_primes hq hr, VP]

theorem floor_ge_two {q : ℝ} (hq : 2 ≤ q) : 2 ≤ ⌊q⌋₊ :=
  Nat.le_floor (by norm_num; exact hq)

theorem twice_floor {q : ℝ} (hq : 2 ≤ q) : q ≤ 2 * ⌊q⌋₊ := by
  have h : (2 : ℝ) ≤ ⌊q⌋₊ := by exact_mod_cast floor_ge_two hq
  linarith [Nat.lt_floor_add_one q]

theorem log_floor_bound {q : ℝ} (hq : 2 ≤ q) :
    log q ≤ log 2 + log ⌊q⌋₊ := by
  have h : (2 : ℝ) ≤ ⌊q⌋₊ := by exact_mod_cast floor_ge_two hq
  rw [← log_mul (by norm_num) (by linarith)]
  exact log_le_log (by linarith) (twice_floor hq)

def logCorrection (x : ℝ) := log x / log ⌊x⌋₊

theorem log_floor_limit : Tendsto logCorrection atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => 1 + log 2 / log ⌊x⌋₊) atTop (𝓝 1) := by
    simpa using! ((log_nat_top.comp (tendsto_nat_floor_atTop (α := ℝ))).const_div_atTop
      (log 2)).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with q hq
    have hq' : (2 : ℝ) ≤ ⌊q⌋₊ := by exact_mod_cast floor_ge_two hq
    exact (one_le_div (log_nat_pos (floor_ge_two hq))).mpr
      (log_le_log (by linarith) (Nat.floor_le (by linarith)))
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with q hq
    have hl := log_nat_pos (floor_ge_two hq)
    rw [logCorrection, div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne', one_mul, add_comm]
    exact log_floor_bound hq

theorem log_floor_uniform :
    UniformTail (fun q r : ℝ => (log ⌊q⌋₊ / log ⌊r⌋₊) / (log q / log r)) := by
  intro ε he
  filter_upwards [uniform_ratio one_pos log_floor_limit ε he,
    eventually_ge_atTop (2 : ℝ)] with q h hq r hr
  have hl := log_nat_pos (floor_ge_two hq)
  have hl' := log_nat_pos (floor_ge_two (hq.trans hr))
  have hq' := log_pos (show 1 < q by linarith)
  have hr' := log_pos (show 1 < r by linarith)
  have heq : logCorrection r / logCorrection q =
      (log ⌊q⌋₊ / log ⌊r⌋₊) / (log q / log r) := by unfold logCorrection; field_simp
  rw [← heq]
  exact h r hr

def UniformReal (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, 2 ≤ N ∧ ∀ q r : ℝ, N ≤ q → q ≤ r → |f q r - 1| < ε

theorem floor_transfer {f : ℕ → ℕ → ℝ} (h : UniformNat f) :
    UniformTail (fun q r : ℝ => f ⌊q⌋₊ ⌊r⌋₊) := by
  intro ε he
  obtain ⟨N, _, hN⟩ := h ε he
  filter_upwards [eventually_ge_atTop (N : ℝ)] with q hq r hr
  exact hN _ _ (Nat.le_floor hq) (Nat.floor_mono hr)

theorem real_product_of_nat {w : Ω} (hw : UniformNat (fun q r => ratio q r w)) :
    UniformReal (fun q r => realF q r w / realV q r) := by
  intro ε he
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((floor_transfer hw ε he).and
    (eventually_ge_atTop (2 : ℝ)))
  refine ⟨N, (hN N le_rfl).2, fun q r hq hr => ?_⟩
  have h : 0 ≤ q := le_trans (by norm_num) (hN q hq).2
  simp only [floor_F h (h.trans hr), floor_V h (h.trans hr)]
  exact (hN q hq).1 r hr

theorem real_log_of_nat {w : Ω} (hw : UniformNat (fun q r => FP q r w / (log q / log r))) :
    UniformReal (fun q r => realF q r w / (log q / log r)) := by
  intro ε he
  have hh := uniform_mul (floor_transfer hw) log_floor_uniform
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hh ε he).and (eventually_ge_atTop (2 : ℝ)))
  refine ⟨N, (hN N le_rfl).2, fun q r hq hr => ?_⟩
  have h2 := (hN q hq).2
  have h : 0 ≤ q := by linarith
  have hp := div_pos (log_nat_pos (floor_ge_two h2))
    (log_nat_pos (floor_ge_two (h2.trans hr)))
  simp only [floor_F h (h.trans hr)]
  simpa only [div_mul_div_cancel₀ hp.ne'] using (hN q hq).1 r hr

theorem real_product_asymptotic :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, 2 ≤ N ∧ ∀ q r : ℝ,
      N ≤ q → q ≤ r → |realF q r w / realV q r - 1| < ε :=
  product_asymptotic.mono fun _ h => real_product_of_nat h

theorem real_log_asymptotic :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, 2 ≤ N ∧ ∀ q r : ℝ,
      N ≤ q → q ≤ r → |realF q r w / (log q / log r) - 1| < ε :=
  log_asymptotic.mono fun _ h => real_log_of_nat h

def realSupLoss (q : ℝ) (w : Ω) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ (_ : q ≤ r), ENNReal.ofReal (|realF q r w / realV q r - 1| ^ 2)

theorem floor_sup {q : ℝ} (hq : 0 ≤ q) : realSupLoss q = supLoss ⌊q⌋₊ := by
  funext w
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => le_iSup_of_le ⌊r⌋₊ <|
      le_iSup_of_le (Nat.floor_mono hr) ?_
    rw [floor_F hq (hq.trans hr), floor_V hq (hq.trans hr)]
    exact le_refl _
  · refine iSup_le fun r => iSup_le fun hr => ?_
    rcases hr.eq_or_lt with h | h
    · subst r
      exact le_iSup_of_le q <| le_iSup_of_le le_rfl (by
        rw [floor_F hq hq, floor_V hq hq]; exact le_refl _)
    · have hqr := (Nat.floor_lt hq).mp h
      refine le_iSup_of_le (r : ℝ) <| le_iSup_of_le hqr.le ?_
      rw [floor_F hq (hq.trans hqr.le), floor_V hq (hq.trans hqr.le), Nat.floor_natCast]
      exact le_refl _

theorem realSup_meas {q : ℝ} (hq : 0 ≤ q) : Measurable (realSupLoss q) := by
  rw [floor_sup hq]
  exact measurable_supLoss _

theorem scale_floor {q : ℝ} (hq : 2 ≤ q) :
    q * log q ≤ 4 * scale ⌊q⌋₊ := by
  have hf : (2 : ℝ) ≤ ⌊q⌋₊ := by exact_mod_cast floor_ge_two hq
  have hl : log q ≤ 2 * log ⌊q⌋₊ := by
    linarith [log_floor_bound hq, log_le_log (by norm_num) hf]
  have hp := log_pos (show (1 : ℝ) < q by linarith)
  refine (mul_le_mul (twice_floor hq) hl hp.le (by positivity)).trans ?_
  unfold scale
  exact le_of_eq (by ring)

theorem real_maximal : ∃ c : ℝ, 0 < c ∧ ∃ N : ℝ, 2 ≤ N ∧ ∀ q ≥ N,
    (∫⁻ w, realSupLoss q w ∂μ) ≤ ENNReal.ofReal (c / (q * log q)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((tendsto_nat_floor_atTop (α := ℝ)).eventually maximal_eventually).and
      (eventually_ge_atTop 2))
  have hc := C_pos
  refine ⟨4 * C, by positivity, N, (hN N le_rfl).2, fun q hq => ?_⟩
  obtain ⟨h, h2⟩ := hN q hq
  rw [floor_sup (by linarith : 0 ≤ q)]
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_div_iff₀ (scale_pos (floor_ge_two h2))
    (mul_pos (by linarith) (log_pos (by linarith)))]
  linarith [mul_le_mul_of_nonneg_left (scale_floor h2) hc.le]

/-- A single event for all four uniform asymptotics. -/
theorem joint_asymptotics :
    ∀ᵐ w ∂μ, UniformNat (fun q r => FP q r w / VP q r) ∧
      UniformNat (fun q r => FP q r w / (log q / log r)) ∧
      UniformReal (fun q r => realF q r w / realV q r) ∧
      UniformReal (fun q r => realF q r w / (log q / log r)) := by
  filter_upwards [product_asymptotic] with w hw
  have hl := log_of_product hw
  exact ⟨hw, hl, real_product_of_nat hw, real_log_of_nat hl⟩

end PrimeGrid
end
