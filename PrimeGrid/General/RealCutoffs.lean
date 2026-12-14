module
public import PrimeGrid.General.Asymptotic
public import PrimeGrid.RealCutoffs

/-!
# The general-radius bounds for real cutoffs
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

variable {c q r : ℝ}

def realU (c q r : ℝ) (w : Ω) : Set ℝ :=
  Icc 0 1 \ ⋃ p ∈ realPrimes q r, cell c p (numerator w p)
def realF (c q r : ℝ) (w : Ω) := volume.real (realU c q r w)
def realV (c q r : ℝ) := ∏ p ∈ realPrimes q r, fac (2*c) p

theorem realU_finite (c q r : ℝ) (w : Ω) : volume (realU c q r w) ≠ ∞ :=
  finite_unit Set.sdiff_subset

theorem realV_pos (c : ℝ) (h : 2*c ≤ q) (r : ℝ) : 0 < realV c q r :=
  Finset.prod_pos fun _ hp => fac_pos (h.trans_lt (mem_realPrimes.mp hp).1)
    (mem_realPrimes.mp hp).2.2.pos

theorem floor_U (c : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (w : Ω) :
    realU c q r w = UP c ⌊q⌋₊ ⌊r⌋₊ w := by rw [realU, floor_primes hq hr, UP]

theorem floor_F (c : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) (w : Ω) :
    realF c q r w = FP c ⌊q⌋₊ ⌊r⌋₊ w := congrArg volume.real (floor_U c hq hr w)

theorem floor_V (c : ℝ) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    realV c q r = V (2*c) ⌊q⌋₊ ⌊r⌋₊ := by rw [realV, floor_primes hq hr, V]

def realSupLoss (c q : ℝ) (w : Ω) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ (_ : q ≤ r), ENNReal.ofReal |realF c q r w / realV c q r - 1|

theorem floor_sup (c : ℝ) (hq : 0 ≤ q) : realSupLoss c q = supLoss c ⌊q⌋₊ := by
  funext w
  apply le_antisymm
  · refine iSup_le fun r => iSup_le fun hr => le_iSup_of_le ⌊r⌋₊ <|
      le_iSup_of_le (Nat.floor_mono hr) ?_
    rw [floor_F c hq (hq.trans hr), floor_V c hq (hq.trans hr)]
    exact le_refl _
  · refine iSup_le fun r => iSup_le fun hr => ?_
    rcases hr.eq_or_lt with h|h
    · subst r
      exact le_iSup_of_le q <| le_iSup_of_le le_rfl (by
        rw [floor_F c hq hq, floor_V c hq hq]; exact le_refl _)
    · have hqr := (Nat.floor_lt hq).mp h
      refine le_iSup_of_le (r : ℝ) <| le_iSup_of_le hqr.le ?_
      rw [floor_F c hq (hq.trans hqr.le), floor_V c hq (hq.trans hqr.le), Nat.floor_natCast]
      exact le_refl _

theorem realSup_meas (c : ℝ) (hq : 0 ≤ q) : Measurable (realSupLoss c q) := by
  rw [floor_sup c hq]
  exact measurable_supLoss ..

theorem real_maximal (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℝ, 2 ≤ N ∧ 2*c < N ∧ ∀ q ≥ N,
      (∫⁻ w, ⨆ r : ℝ, ⨆ (_ : q ≤ r), ENNReal.ofReal |realF c q r w / realV c q r - 1| ∂μ)
        ≤ ENNReal.ofReal (K / log q) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (((tendsto_nat_floor_atTop (α:=ℝ)).eventually (maximal_eventually hc)).and
      ((eventually_ge_atTop 2).and (eventually_gt_atTop (2*c))))
  have hp := C_pos hc
  refine ⟨2*C c, by positivity,N,(hN N le_rfl).2.1,(hN N le_rfl).2.2,fun q hq => ?_⟩
  obtain ⟨h,h₂,_⟩ := hN q hq
  change (∫⁻ w, realSupLoss c q w ∂μ) ≤ _
  rw [floor_sup c (by linarith : 0 ≤ q)]
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  have hf : (2:ℝ) ≤ ⌊q⌋₊ := by exact_mod_cast floor_ge_two h₂
  have hl : log q ≤ 2 * log ⌊q⌋₊ := by
    linarith [log_floor_bound h₂, log_le_log (by norm_num) hf]
  rw [div_le_div_iff₀ (log_nat_pos (floor_ge_two h₂)) (log_pos (by linarith))]
  linarith [mul_le_mul_of_nonneg_left hl hp.le]

theorem real_product_of_nat {w : Ω} (hw : UniformNat (fun q r => ratio c q r w)) :
    UniformReal (fun q r => realF c q r w / realV c q r) := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((floor_transfer hw ε he).and
    (eventually_ge_atTop (2:ℝ)))
  refine ⟨N,(hN N le_rfl).2,fun q r hq hr => ?_⟩
  have h : 0 ≤ q := le_trans (by norm_num) (hN q hq).2
  simp only [floor_F c h (h.trans hr), floor_V c h (h.trans hr)]
  exact (hN q hq).1 r hr

theorem real_log_of_nat {w : Ω}
    (hw : UniformNat (fun q r => FP c q r w / logTarget (2*c) q r)) :
    UniformReal (fun q r => realF c q r w / (log q / log r) ^ (2*c)) := by
  intro ε he
  have hh := uniform_mul (floor_transfer hw) (uniform_power log_floor_uniform (2*c))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hh ε he).and (eventually_ge_atTop (2:ℝ)))
  refine ⟨N,(hN N le_rfl).2,fun q r hq hr => ?_⟩
  have h₂ := (hN q hq).2
  have h : 0 ≤ q := by linarith
  have hp := div_pos (log_nat_pos (floor_ge_two h₂))
    (log_nat_pos (floor_ge_two (h₂.trans hr)))
  have hp' : 0 < log q / log r := div_pos (log_pos (by linarith)) (log_pos (by linarith))
  have hu := (hN q hq).1 r hr
  dsimp only at hu ⊢
  rw [floor_F c h (h.trans hr)]
  rw [logTarget, Real.div_rpow hp.le hp'.le, div_mul_div_cancel₀
    (Real.rpow_pos_of_pos hp _).ne'] at hu
  exact hu

theorem real_product_asymptotic (c : ℝ) (hc : 0 < c) :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, 2 ≤ N ∧ ∀ q r : ℝ,
      N ≤ q → q ≤ r → |realF c q r w / realV c q r - 1| < ε :=
  (product_asymptotic c hc).mono fun _ h => real_product_of_nat h

theorem real_log_asymptotic (c : ℝ) (hc : 0 < c) :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, 2 ≤ N ∧ ∀ q r : ℝ,
      N ≤ q → q ≤ r → |realF c q r w / (log q / log r) ^ (2*c) - 1| < ε :=
  (log_asymptotic c hc).mono fun _ h => real_log_of_nat h

theorem joint_asymptotics (c : ℝ) (hc : 0 < c) :
    ∀ᵐ w ∂μ, UniformNat (fun q r => FP c q r w / V (2*c) q r) ∧
      UniformNat (fun q r => FP c q r w / (log q / log r) ^ (2*c)) ∧
      UniformReal (fun q r => realF c q r w / realV c q r) ∧
      UniformReal (fun q r => realF c q r w / (log q / log r) ^ (2*c)) := by
  filter_upwards [product_asymptotic c hc] with w hw
  have hl := log_of_product hc hw
  exact ⟨hw,hl,real_product_of_nat hw,real_log_of_nat hl⟩

theorem uniform_limit {α : Type} [LinearOrder α] {f : α → α → ℝ} (h : UniformTail f) :
    Tendsto (fun q => ⨆ r : α, ⨆ (_ : q ≤ r), ENNReal.ofReal |f q r - 1|) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε he
  obtain ⟨δ,_,hd,hu⟩ := ENNReal.lt_iff_exists_real_btwn.mp he
  filter_upwards [h δ (ENNReal.ofReal_pos.mp hd)] with q hq
  exact iSup_le fun r => iSup_le fun hr =>
    (ENNReal.ofReal_le_ofReal (hq r hr).le).trans hu.le

theorem uniformReal_tail {f : ℝ → ℝ → ℝ} (hf : UniformReal f) : UniformTail f := by
  intro ε hε
  obtain ⟨N,_,hN⟩ := hf ε hε
  exact eventually_atTop.mpr ⟨N, fun q hq r hr => hN q r hq hr⟩

/-- G2 and G3 in literal extended-supremum form on a single event for fixed c. -/
theorem joint_limits (c : ℝ) (hc : 0 < c) :
    ∀ᵐ w ∂μ,
      Tendsto (fun q : ℕ => ⨆ r : ℕ, ⨆ (_ : q ≤ r),
        ENNReal.ofReal |FP c q r w / V (2*c) q r - 1|) atTop (𝓝 0) ∧
      Tendsto (fun q : ℕ => ⨆ r : ℕ, ⨆ (_ : q ≤ r),
        ENNReal.ofReal |FP c q r w / (log q / log r) ^ (2*c) - 1|) atTop (𝓝 0) ∧
      Tendsto (fun q : ℝ => ⨆ r : ℝ, ⨆ (_ : q ≤ r),
        ENNReal.ofReal |realF c q r w / realV c q r - 1|) atTop (𝓝 0) ∧
      Tendsto (fun q : ℝ => ⨆ r : ℝ, ⨆ (_ : q ≤ r),
        ENNReal.ofReal |realF c q r w / (log q / log r) ^ (2*c) - 1|) atTop (𝓝 0) := by
  filter_upwards [joint_asymptotics c hc] with w hw
  exact ⟨uniform_limit ((uniformNat_iff _).mp hw.1),
    uniform_limit ((uniformNat_iff _).mp hw.2.1),
    uniform_limit (uniformReal_tail hw.2.2.1),
    uniform_limit (uniformReal_tail hw.2.2.2)⟩

end PrimeGrid.General
end
