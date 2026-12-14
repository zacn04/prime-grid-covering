module
public import PrimeGrid.General.Infinite
public import Mathlib.Analysis.PSeries

/-!
# Borel–Cantelli along lower cutoffs with quadratic logarithm
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

variable {c : ℝ} {q r t j : ℕ}

def subseq (m : ℕ) := (2 : ℕ) ^ (m^2)
def bad (c ε : ℝ) (m : ℕ) := {w : Ω | ENNReal.ofReal ε ≤ supLoss c (subseq m) w}

theorem subseq_strict : StrictMono subseq := by
  intro m n hm
  exact pow_lt_pow_right₀ (by decide : 1 < (2:ℕ))
    (by nlinarith : m^2 < n^2)

theorem subseq_top : Tendsto subseq atTop atTop := subseq_strict.tendsto_atTop

theorem log_subseq (m : ℕ) : log (subseq m) = (m:ℝ)^2 * log 2 := by
  unfold subseq
  push_cast
  rw [log_pow]
  push_cast
  rfl

theorem markov (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, μ (bad c ε m) ≤
      ENNReal.ofReal (C c / log 2 / ε * (1 / (m:ℝ)^2)) := by
  filter_upwards [subseq_top.eventually (maximal_eventually hc)] with m hm
  have h := (meas_ge_le_lintegral_div (measurable_supLoss c (subseq m)).aemeasurable
    (ENNReal.ofReal_pos.mpr he).ne' ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right hm _)
  apply h.trans
  rw [← ENNReal.ofReal_div_of_pos he, log_subseq]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

theorem failure_series (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, (∑' m : ℕ, μ (bad c ε (m+N))) ≠ ∞ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (markov hc he)
  let a := C c / log 2 / ε
  have ha : 0 ≤ a := by have := C_pos hc; unfold a; positivity
  have hs : Summable (fun m : ℕ => a * (1 / ((m+N:ℕ):ℝ)^2)) :=
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).comp_injective
      (i:=fun m => m+N) (fun _ _ h => Nat.add_right_cancel h)).mul_left a
  refine ⟨N, ne_of_lt ((ENNReal.tsum_le_tsum fun m => hN (m+N) (Nat.le_add_left ..)).trans_lt ?_)⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  exact ENNReal.ofReal_lt_top

theorem subsequence_ae (hc : 0 < c) :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
      ∀ r : ℕ, |ratio c (subseq m) r w - 1| < ε := by
  have ha : ∀ᵐ w ∂μ, ∀ e : {x : ℚ // 0 < x}, ∀ᶠ m : ℕ in atTop,
      w ∉ bad c (e.val : ℝ) m := by
    refine ae_all_iff.mpr fun e => ?_
    obtain ⟨N,hN⟩ := failure_series hc (show (0:ℝ) < e.val by exact_mod_cast e.property)
    filter_upwards [ae_eventually_notMem (μ:=μ) (s:=fun m => bad c e.val (m+N)) hN] with w hw
    obtain ⟨k,hk⟩ := eventually_atTop.mp hw
    filter_upwards [eventually_ge_atTop (k+N)] with m hm
    simpa only [Nat.sub_add_cancel (show N ≤ m by omega)] using hk (m-N) (by omega)
  filter_upwards [ha] with w hw ε he
  obtain ⟨e,h₁,h₂⟩ := exists_rat_btwn he
  filter_upwards [hw ⟨e, by exact_mod_cast h₁⟩] with m hm r
  rcases le_total (subseq m) r with hr|hr
  · have hu : supLoss c (subseq m) w < ENNReal.ofReal (e:ℝ) := lt_of_not_ge hm
    have hl : ENNReal.ofReal |ratio c (subseq m) r w - 1| ≤ supLoss c (subseq m) w :=
      le_iSup_of_le r (le_iSup_of_le hr le_rfl)
    exact ((ENNReal.ofReal_lt_ofReal_iff h₁).mp (hl.trans_lt hu)).trans h₂
  · simpa [ratio, FP_empty c hr, V_empty _ hr] using he

def block (c : ℝ) (m : ℕ) := V (2*c) (subseq m) (subseq (m+1))

theorem block_tendsto (hc : 0 < c) : Tendsto (block c) atTop (𝓝 1) := by
  refine block_limit (by positivity) subseq_top
    (.of_forall fun _ => subseq_strict.monotone (Nat.le_succ _)) ?_
  have hd : Tendsto (fun m : ℕ => 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have ht := hd.pow 2
  rw [one_pow] at ht
  apply ht.congr'
  filter_upwards with m
  rw [log_subseq, log_subseq, Nat.cast_add, Nat.cast_one]
  have := log_pos (by norm_num : (1:ℝ) < 2)
  field_simp
  ring

/-- The upper comparison also holds for r below b by using the empty window. -/
theorem sandwich (hc : 0 < c) {a b : ℕ} (h : 2*c ≤ a)
    (ha : a ≤ q) (hb : q ≤ b) (hr : q ≤ r) (w : Ω) :
    ratio c a r w * V (2*c) a b ≤ ratio c q r w ∧
    ratio c q r w ≤ ratio c b r w / V (2*c) a b := by
  have hs : 0 ≤ 2*c := by positivity
  have hu : V (2*c) a b * V (2*c) b r ≤ V (2*c) q r := by
    rcases le_total b r with h'|h'
    · rw [← V_chain _ (ha.trans hb) h']
      exact V_mono hs h ha r
    · rw [V_empty _ h', mul_one]
      exact (V_anti hs h h').trans (V_mono hs h ha r)
  unfold ratio
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left (V_anti hs h hb)
      (div_nonneg (FP_nonneg ..) (V_pos h r).le))
    rw [V_chain _ ha hr, div_mul_eq_div_div, div_right_comm, div_mul_cancel₀ _ (V_pos h q).ne']
    exact div_le_div_of_nonneg_right (FP_mono c ha r w)
      (V_pos (h.trans (Nat.cast_le.mpr ha)) _).le
  · rw [← div_mul_eq_div_div, mul_comm (V _ b r)]
    exact div_le_div₀ (FP_nonneg ..) (FP_mono c hb r w)
      (mul_pos (V_pos h _) (V_pos (h.trans (Nat.cast_le.mpr (ha.trans hb))) _)) hu

theorem bracket {k : ℕ} (hk : subseq k ≤ q) :
    ∃ m ≥ k, subseq m ≤ q ∧ q < subseq (m+1) := by
  have h : ∃ n : ℕ, q < subseq n := (subseq_top.eventually (eventually_gt_atTop q)).exists
  have ht := Nat.find_spec h
  have hn : k < Nat.find h := subseq_strict.lt_iff_lt.mp (hk.trans_lt ht)
  refine ⟨Nat.find h - 1, by omega, ?_, by rwa [Nat.sub_add_cancel (by omega)]⟩
  exact le_of_not_gt (Nat.find_min h (by omega))

theorem interpolate (hc : 0 < c) (w : Ω)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, |ratio c (subseq m) r w - 1| < ε) :
    UniformNat (fun q r => ratio c q r w) := by
  intro ε he
  have hl : ∀ᶠ m : ℕ in atTop, 1 - ε < (1 - ε / 2) * block c m :=
    ((block_tendsto hc).const_mul (1 - ε / 2)).eventually_const_lt (by linarith)
  have hu : ∀ᶠ m : ℕ in atTop, (1 + ε / 2) / block c m < 1 + ε :=
    (tendsto_const_nhds (x := 1 + ε / 2) |>.div (block_tendsto hc) one_ne_zero).eventually_lt_const
      (by linarith)
  have ht := subseq_top.eventually (good hc)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (ht.and (hl.and (hu.and (hw (ε / 2) (by linarith)))))
  refine ⟨subseq k,(hk k le_rfl).1.1.1,fun q r hq hr => ?_⟩
  obtain ⟨m,hm,ha,hb⟩ := bracket hq
  obtain ⟨hg,hl,hu,hx⟩ := hk m hm
  obtain ⟨h₁,h₂⟩ := sandwich hc hg.large ha hb.le hr w
  have h₃ := (abs_lt.mp (hx r)).1
  have h₄ := (abs_lt.mp ((hk (m+1) (by omega)).2.2.2 r)).2
  have hd : 0 < block c m := V_pos hg.large _
  have low : 1 - ε < ratio c q r w := (hl.trans_le
      (mul_le_mul_of_nonneg_right (show 1 - ε / 2 ≤ ratio c (subseq m) r w by linarith)
        hd.le)).trans_le h₁
  have high : ratio c q r w < 1 + ε := h₂.trans_lt ((div_le_div_of_nonneg_right
      (show ratio c (subseq (m+1)) r w ≤ 1 + ε / 2 by linarith) hd.le).trans_lt hu)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem product_asymptotic (c : ℝ) (hc : 0 < c) :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ q r : ℕ,
      N ≤ q → q ≤ r → |FP c q r w / V (2*c) q r - 1| < ε :=
  (subsequence_ae hc).mono fun w hw => interpolate hc w hw

theorem log_of_product (hc : 0 < c) {w : Ω} (hw : UniformNat (fun q r => ratio c q r w)) :
    UniformNat (fun q r => FP c q r w / logTarget (2*c) q r) := by
  have h := uniform_mul ((uniformNat_iff _).mp hw) (mertens_uniform (show 0 ≤ 2*c by positivity))
  apply (uniformNat_iff _).mpr
  intro ε he
  filter_upwards [h ε he, good hc] with q hq hg r hr
  simpa only [ratio, div_mul_div_cancel₀ (V_pos hg.large r).ne'] using hq r hr

theorem log_asymptotic (c : ℝ) (hc : 0 < c) :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ q r : ℕ,
      N ≤ q → q ≤ r → |FP c q r w / (log q / log r) ^ (2*c) - 1| < ε :=
  (product_asymptotic c hc).mono fun _ h => log_of_product hc h

end PrimeGrid.General
end
