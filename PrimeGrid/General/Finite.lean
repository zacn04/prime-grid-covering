module
public import PrimeGrid.General.Martingale
public import PrimeGrid.General.Arithmetic

/-!
# Finite prime windows and their maximal moments
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

open Function
variable {n : ℕ} {d : Fin n → ℕ} {c : ℝ}
variable {q r t j : ℕ}

theorem before (i : Fin (len q t)) :
    (past (len q t) i.val).image (enum q t) = primes q (enum q t i - 1) := by
  ext p
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    have he := mem_primes.mp (enum_mem k)
    have hlt := (enum q t).strictMono (show k < i from mem_past.mp hk)
    exact mem_primes.mpr ⟨he.1, by omega, he.2.2⟩
  · intro h
    obtain ⟨h₁,h₂,h₃⟩ := mem_primes.mp h
    have hp := enum_ge i
    obtain ⟨k, rfl⟩ := enum_surj (mem_primes.mpr
      ⟨h₁, h₂.trans ((Nat.sub_le _ _).trans (mem_primes.mp (enum_mem i)).2.1), h₃⟩)
    exact Finset.mem_image.mpr ⟨k,mem_past.mpr (show k < i from
      (enum q t).lt_iff_lt.mp (by omega)),rfl⟩

theorem v_prefix (c : ℝ) (h : (past (len q t) j).image (enum q t) = primes q r) :
    v c (enum q t) j = V (2*c) q r := by
  rw [V, ← h, Finset.prod_image (enum q t).injective.injOn]
  rfl

theorem enum_large (h : Good c q) (i : Fin (len q t)) : 2*c < enum q t i :=
  h.large.trans_lt (Nat.cast_lt.mpr (mem_primes.mp (enum_mem i)).1)

theorem all_indices (q t : ℕ) :
    (Finset.univ.image (enum q t)) = primes q t := by
  ext p
  rw [Finset.mem_image]
  exact ⟨fun ⟨i,_,hi⟩ => hi ▸ enum_mem i, fun hp => by
    obtain ⟨i,hi⟩ := enum_surj hp
    exact ⟨i,Finset.mem_univ _,hi⟩⟩

theorem enum_sum (q t : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ primes q t, f p = ∑ i, f (enum q t i) := by
  rw [← all_indices q t, Finset.sum_image (enum q t).injective.injOn]

theorem variation_bound (hc : 0 < c) (h : Good c q) (ht : q ≤ t) :
    (𝔼 w, variation c (enum q t) (len q t) w) ≤ driftConst c / log q := by
  apply le_trans _ (h.2.2.2.1 t ht)
  unfold driftSum variation
  rw [Finset.expect_sum_comm, past_all, enum_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.expect_div, v_prefix c (image_past i)]
  exact div_le_div_of_nonneg_right (expected_drift hc
    (mem_primes.mp (enum_mem i)).2.2.pos h.1 enum_ge (enum q t).injective (before i))
    (V_pos h.large _).le

theorem expect_F_le (hc : 0 < c) (h : Good c q) (ht : q ≤ t)
    (i : Fin (len q t)) :
    (𝔼 w, F c (enum q t) i w) ≤ 2 * v c (enum q t) i := by
  apply (F_le_product enum_ge (enum_large h) i.isLt.le).trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by linarith [(variation_bound hc h ht).trans h.2.2.2.2])
    (v_pos enum_ge (enum_large h) i).le

theorem second_sum (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) (hj : j ≤ n) :
    (𝔼 w, Y c d j w ^ 2) = ∑ i ∈ past n j,
      (𝔼 w, (Y c d (i.val+1) w - Y c d i w)^2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let i : Fin n := ⟨j,hj⟩
    rw [second_step hd hs i, past_step i, Finset.sum_insert (by simp), add_comm]
    rw [ih (Nat.le_of_succ_le hj)]

theorem increment_bound (hc : 0 < c) (h : Good c q) (ht : q ≤ t)
    (i : Fin (len q t)) :
    (𝔼 w, (Y c (enum q t) (i.val+1) w - Y c (enum q t) i w)^2) ≤
      4 * edge c * squareTerm (2*c) q (enum q t i) := by
  have hp := (mem_primes.mp (enum_mem i)).2.2.pos
  have : NeZero (enum q t i) := ⟨hp.ne'⟩
  have he := edge_pos hc
  have hu := v_pos (d:=enum q t) enum_ge (enum_large h) i
  have hv := v_pos (d:=enum q t) enum_ge (enum_large h) (i.val+1)
  have hf := fac_half (h.2.1.trans (Nat.cast_le.mpr (mem_primes.mp (enum_mem i)).1.le)) hp
  have hx : (𝔼 w, F c (enum q t) i w) ≤ 4 * v c (enum q t) (i.val+1) := by
    apply (expect_F_le hc h ht i).trans
    rw [v_step]
    nlinarith [mul_le_mul_of_nonneg_left hf hu.le]
  rw [← resample i]
  apply (Finset.expect_le_expect (fun w _ => increment_variance hc enum_ge (enum_large h) i w)).trans
  rw [← Finset.expect_div, ← Finset.expect_div, ← Finset.mul_expect,
    squareTerm, ← v_prefix c (image_past i)]
  apply (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx he.le) (sq_nonneg _))
    (sq_nonneg _)).trans
  exact le_of_eq (by field_simp)

def varianceConst (c : ℝ) := 16 * edge c * squareConst

theorem varianceConst_pos (hc : 0 < c) : 0 < varianceConst c :=
  mul_pos (mul_pos (by norm_num) (edge_pos hc)) squareConst_pos

theorem finite_second (hc : 0 < c) (h : Good c q) (ht : q ≤ t) :
    (𝔼 w, Y c (enum q t) (len q t) w ^ 2) ≤ 4 * edge c * (squareConst / scale q) := by
  rw [second_sum enum_ge (enum_large h) le_rfl, past_all]
  apply (Finset.sum_le_sum (fun i _ => increment_bound hc h ht i)).trans
  rw [← Finset.mul_sum, ← enum_sum q t (squareTerm (2*c) q)]
  exact mul_le_mul_of_nonneg_left (h.2.2.1 t ht) (by have := edge_pos hc; positivity)

theorem finite_doob (hc : 0 < c) (h : Good c q) (ht : q ≤ t) :
    (𝔼 w, absMax (Y c (enum q t)) (len q t) w ^ 2) ≤ varianceConst c / scale q := by
  apply (doob_L2 enum_ge (enum_large h)).trans
  apply (mul_le_mul_of_nonneg_left (finite_second hc h ht) (by norm_num : (0:ℝ) ≤ 4)).trans
  unfold varianceConst
  exact le_of_eq (by ring)

/-- Cauchy–Schwarz for a finite probability average against the constant one. -/
theorem mean_square {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) :
    (𝔼 x, f x)^2 ≤ 𝔼 x, f x ^ 2 := by
  let m := 𝔼 x, f x
  have h : 0 ≤ 𝔼 x, (f x ^ 2 - 2*m*f x + m^2) :=
    Finset.expect_nonneg fun i _ => by nlinarith [sq_nonneg (f i - m)]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.mul_expect,
    Fintype.expect_const] at h
  unfold m at h
  linarith

def maxError (c : ℝ) (d : Fin n → ℕ) := absMax (fun j w => X c d j w - 1) n
def C (c : ℝ) := √(varianceConst c) + driftConst c

theorem C_pos (hc : 0 < c) : 0 < C c :=
  add_pos_of_nonneg_of_pos (sqrt_nonneg _) (driftConst_pos hc)

theorem finite_first (hc : 0 < c) (h : Good c q) (ht : q ≤ t) :
    (𝔼 w, absMax (Y c (enum q t)) (len q t) w) ≤ √(varianceConst c) / log q := by
  have := sample_nonempty (d:=enum q t) enum_ge
  have hl := log_nat_pos h.1.1
  have hs : log q ^ 2 ≤ scale q := by
    rw [sq, scale]
    exact mul_le_mul_of_nonneg_right (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < q by have := h.1.1; positivity)]) hl.le
  have he := (mean_square _).trans ((finite_doob hc h ht).trans
    (div_le_div_of_nonneg_left (varianceConst_pos hc).le (by positivity) hs))
  simpa only [sqrt_div (varianceConst_pos hc).le, sqrt_sq hl.le] using Real.le_sqrt_of_sq_le he

theorem maxError_le (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) (w : Sample d) :
    maxError c d w ≤ absMax (Y c d) n w + variation c d n w := by
  apply peak_le
  intro j hj
  change |X c d j w - 1| ≤ _
  rw [show X c d j w - 1 = Y c d j w + D c d j w by unfold Y M; ring]
  exact (abs_add_le ..).trans (add_le_add (le_peak (fun k => |Y c d k w|) hj)
    ((D_bound hd hs j w).trans (variation_mono hd hs w hj)))

theorem finite_maximal (hc : 0 < c) (h : Good c q) (ht : q ≤ t) :
    (𝔼 w, maxError c (enum q t) w) ≤ C c / log q := by
  apply (Finset.expect_le_expect fun w _ => maxError_le enum_ge (enum_large h) w).trans
  rw [Finset.expect_add_distrib, C, add_div]
  exact add_le_add (finite_first hc h ht) (variation_bound hc h ht)

end PrimeGrid.General
end
