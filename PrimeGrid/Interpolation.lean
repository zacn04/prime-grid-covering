module
public import PrimeGrid.Dyadic

/-!
# Moving the lower cutoff

For a ≤ q ≤ b and q ≤ r the normalized ratios are compared using VP(a,b).
If r < b the upper comparison window is empty. The same two inequalities
therefore handle short and long windows. Specialize to consecutive powers of 2.
-/

@[expose] public section

open Filter Real
open scoped Topology
noncomputable section
namespace PrimeGrid

theorem VP_chain {a q r : ℕ} (ha : a ≤ q) (hq : q ≤ r) :
    VP a q * VP q r = VP a r := by
  rw [VP_eq ha, VP_eq hq, VP_eq (ha.trans hq)]
  have := P_pos a
  have := P_pos q
  field_simp

theorem VP_mono {a q : ℕ} (ha : a ≤ q) (r : ℕ) : VP a r ≤ VP q r := by
  rcases le_total q r with h | h
  · rw [← VP_chain ha h]
    exact mul_le_of_le_one_left (VP_pos _ _).le (VP_le_one _ _)
  · rw [VP_empty h]
    exact VP_le_one _ _

theorem VP_anti (a : ℕ) {q b : ℕ} (hb : q ≤ b) : VP a b ≤ VP a q := by
  rcases le_total a q with h | h
  · rw [← VP_chain h hb]
    exact mul_le_of_le_one_right (VP_pos _ _).le (VP_le_one _ _)
  · rw [VP_empty h]
    exact VP_le_one _ _

/-- If r < b, the empty upper window has normalized mass one. -/
theorem sandwich {a q b r : ℕ} (ha : a ≤ q) (hb : q ≤ b) (hr : q ≤ r) (w : Ω) :
    ratio a r w * VP a b ≤ ratio q r w ∧ ratio q r w ≤ ratio b r w / VP a b := by
  have h : VP a b * VP b r ≤ VP q r := by
    rcases le_total b r with h | h
    · rw [VP_chain (ha.trans hb) h]
      exact VP_mono ha r
    · rw [VP_empty h, mul_one]
      exact (VP_anti a h).trans (VP_mono ha r)
  unfold ratio
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left (VP_anti a hb)
      (div_nonneg (FP_nonneg _ _ _) (VP_pos _ _).le)) ?_
    rw [← VP_chain ha hr, div_mul_eq_div_div, div_right_comm,
      div_mul_cancel₀ _ (VP_pos a q).ne']
    exact div_le_div_of_nonneg_right (FP_mono ha r w) (VP_pos _ _).le
  · rw [← div_mul_eq_div_div, mul_comm (VP b r)]
    exact div_le_div₀ (FP_nonneg _ _ _) (FP_mono hb r w)
      (mul_pos (VP_pos _ _) (VP_pos _ _)) h

def block (m : ℕ) := VP (2 ^ m) (2 ^ (m + 1))

theorem block_tendsto : Tendsto block atTop (𝓝 1) := by
  obtain ⟨c, hc, h⟩ := mertens
  have hs := dyadic_top.comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun m : ℕ => L (2 ^ (m + 1)) / L (2 ^ m)) atTop (𝓝 1) := by
    simpa only [div_self hc.ne'] using! (h.comp hs).div (h.comp dyadic_top) hc.ne'
  have hd : Tendsto (fun m : ℕ => 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hh := hr.mul hd
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [dyadic_top.eventually (eventually_ge_atTop 2)] with m hm
  have hle : (2 : ℕ) ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have he : 1 - 1 / ((m : ℝ) + 1) = log ((2 ^ m : ℕ) : ℝ) / log ((2 ^ (m + 1) : ℕ) : ℝ) := by
    push_cast
    rw [log_pow, log_pow]
    have := log_pos (show (1 : ℝ) < 2 by norm_num)
    push_cast
    field_simp
    ring
  change L (2 ^ (m + 1)) / L (2 ^ m) * _ = block m
  rw [he, ← VP_ratio hm hle, div_mul_cancel₀ _ (div_pos (log_nat_pos hm)
    (log_nat_pos (hm.trans hle))).ne']
  rfl

/-- One threshold for both cutoffs. -/
def UniformNat (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ q r : ℕ, N ≤ q → q ≤ r → |f q r - 1| < ε

theorem interpolate (w : Ω)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ r, |ratio (2 ^ m) r w - 1| < ε) :
    UniformNat (fun q r => ratio q r w) := by
  intro ε he
  have hl : ∀ᶠ m : ℕ in atTop, 1 - ε < (1 - ε / 2) * block m :=
    (block_tendsto.const_mul (1 - ε / 2)).eventually_const_lt (by linarith)
  have hu : ∀ᶠ m : ℕ in atTop, (1 + ε / 2) / block m < 1 + ε :=
    (tendsto_const_nhds (x := 1 + ε / 2) |>.div block_tendsto one_ne_zero).eventually_lt_const
      (by linarith)
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hl.and (hu.and (hw (ε / 2) (by linarith))))
  refine ⟨max 2 (2 ^ k), le_max_left _ _, fun q r hq hr => ?_⟩
  let m := Nat.log 2 q
  have hm : k ≤ m := by
    simpa [Nat.log_pow (by decide : 1 < 2), m] using
      (Nat.log_mono_right (b := 2) ((le_max_right _ _).trans hq))
  have ha := Nat.pow_log_le_self 2 (show q ≠ 0 by omega)
  have hb := Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  obtain ⟨h₁, h₂⟩ := sandwich ha hb.le hr w
  have h₃ := (abs_lt.mp ((hk m hm).2.2 r)).1
  have h₄ := (abs_lt.mp ((hk (m + 1) (by omega)).2.2 r)).2
  have hd : 0 < block m := VP_pos _ _
  have low : 1 - ε < ratio q r w := ((hk m hm).1.trans_le
      (mul_le_mul_of_nonneg_right (show 1 - ε / 2 ≤ ratio (2 ^ m) r w by linarith) hd.le)).trans_le
        h₁
  have high : ratio q r w < 1 + ε := h₂.trans_lt ((div_le_div_of_nonneg_right
      (show ratio (2 ^ (m + 1)) r w ≤ 1 + ε / 2 by linarith) hd.le).trans_lt (hk m hm).2.1)
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem product_asymptotic :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 2 ≤ N ∧ ∀ q r : ℕ,
      N ≤ q → q ≤ r → |FP q r w / VP q r - 1| < ε :=
  dyadic_ae.mono fun w hw => interpolate w hw

end PrimeGrid
end
