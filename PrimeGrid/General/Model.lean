module
public import PrimeGrid.General.Components
public import PrimeGrid.Laws

/-!
# Finite clipped-cell process and predictable random compensation
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

open Function
variable {n : ℕ} {d : Fin n → ℕ} {c : ℝ}

def U (c : ℝ) (d : Fin n → ℕ) (j : ℕ) (w : Sample d) := prefixSet c (past n j) w
def F (c : ℝ) (d : Fin n → ℕ) (j : ℕ) (w : Sample d) := volume.real (U c d j w)
def v (c : ℝ) (d : Fin n → ℕ) (j : ℕ) := ∏ i ∈ past n j, fac (2*c) (d i)
def delta (c : ℝ) (d : Fin n → ℕ) (i : Fin n) (w : Sample d) := drift c (U c d i w) (d i)
def lost (c : ℝ) (d : Fin n → ℕ) (i : Fin n) (w : Sample d) := hit c (U c d i w) (d i) (w i)
def D (c : ℝ) (d : Fin n → ℕ) (j : ℕ) (w : Sample d) :=
  ∑ i ∈ past n j, delta c d i w / v c d (i.val+1)
def variation (c : ℝ) (d : Fin n → ℕ) (j : ℕ) (w : Sample d) :=
  ∑ i ∈ past n j, |delta c d i w| / v c d (i.val+1)
def X (c : ℝ) (d : Fin n → ℕ) (j : ℕ) (w : Sample d) := F c d j w / v c d j
def M (c : ℝ) (d : Fin n → ℕ) (j : ℕ) (w : Sample d) := X c d j w - D c d j w
def Y (c : ℝ) (d : Fin n → ℕ) (j : ℕ) (w : Sample d) := M c d j w - 1

theorem U_subset (c : ℝ) (d : Fin n → ℕ) (j : ℕ) (w : Sample d) :
    U c d j w ⊆ Icc 0 1 := sdiff_subset

theorem U_measurable (c : ℝ) (d : Fin n → ℕ) (j : ℕ) (w : Sample d) :
    MeasurableSet (U c d j w) := measurable_prefix ..

theorem U_finite (c : ℝ) (d : Fin n → ℕ) (j : ℕ) (w : Sample d) :
    volume (U c d j w) ≠ ∞ := finite_unit (U_subset ..)


theorem v_pos (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) (j : ℕ) :
    0 < v c d j := Finset.prod_pos fun i _ =>
  fac_pos (hs i) (lt_of_lt_of_le (by decide) (hd i))

theorem v_step (c : ℝ) (d : Fin n → ℕ) (i : Fin n) :
    v c d (i.val+1) = v c d i * fac (2*c) (d i) := by
  simp [v, past_step, mul_comm]

theorem D_step (c : ℝ) (d : Fin n → ℕ) (i : Fin n) (w : Sample d) :
    D c d (i.val+1) w = D c d i w + delta c d i w / v c d (i.val+1) := by
  simp [D, past_step, add_comm]

@[simp] theorem F_zero (c : ℝ) (d : Fin n → ℕ) (w : Sample d) : F c d 0 w = 1 := by
  simp [F, U, prefixSet, deleted, Real.volume_real_Icc]

@[simp] theorem M_zero (c : ℝ) (d : Fin n → ℕ) (w : Sample d) : M c d 0 w = 1 := by
  simp [M, X, v, D]

@[simp] theorem Y_zero (c : ℝ) (d : Fin n → ℕ) (w : Sample d) : Y c d 0 w = 0 := by
  simp [Y]

theorem F_step (c : ℝ) (d : Fin n → ℕ) (i : Fin n) (w : Sample d) :
    F c d (i.val+1) w = F c d i w - lost c d i w := by
  have he : U c d (i.val+1) w = U c d i w \ cell c (d i) (w i) := by
    simp only [U, prefixSet, deleted, values, past_step, Finset.set_biUnion_insert]
    grind
  rw [F, he]
  exact eq_sub_of_add_eq (measureReal_sdiff_add_inter (measurable_cell ..) (U_finite c d i w))

theorem U_known (c : ℝ) {j : ℕ} {w w' : Sample d} (h : Agree j w w') :
    U c d j w = U c d j w' := by
  unfold U prefixSet deleted values
  congr 1
  exact iUnion₂_congr fun i hi => by rw [h i (mem_past.mp hi)]

theorem F_known (c : ℝ) (d : Fin n → ℕ) (j : ℕ) : Known j (F c d j) :=
  fun _ _ h => congrArg volume.real (U_known c h)

theorem delta_known (c : ℝ) (d : Fin n → ℕ) (i : Fin n) : Known i.val (delta c d i) :=
  fun _ _ h => by rw [delta, delta, U_known c h]

theorem delta_meas (c : ℝ) (d : Fin n → ℕ) (i : Fin n) :
    Measurable[filtration d i] (delta c d i) := (delta_known c d i).meas

theorem D_known (c : ℝ) (d : Fin n → ℕ) (j : ℕ) : Known j (D c d j) := by
  intro w w' hw
  exact Finset.sum_congr rfl fun i hi => by
    rw [delta_known c d i (hw.mono (mem_past.mp hi).le)]

theorem D_predictable (c : ℝ) (d : Fin n → ℕ) (i : Fin n) :
    Known i.val (D c d (i.val+1)) := by
  intro w w' hw
  rw [D_step, D_step, D_known c d i hw, delta_known c d i hw]

theorem M_known (c : ℝ) (d : Fin n → ℕ) (j : ℕ) : Known j (M c d j) :=
  fun _ _ h => by rw [M, M, X, X, F_known c d j h, D_known c d j h]

theorem Y_known (c : ℝ) (d : Fin n → ℕ) (j : ℕ) : Known j (Y c d j) :=
  fun _ _ h => by rw [Y, Y, M_known c d j h]

theorem M_frozen (c : ℝ) (d : Fin n → ℕ) {j : ℕ} (hj : n ≤ j) :
    M c d (j+1) = M c d j := by
  have h : past n (j + 1) = past n j := by ext i; simp only [mem_past]; omega
  funext w
  simp only [M, X, F, U, v, D, h]

theorem variation_mono (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) (w : Sample d) :
    Monotone (fun j => variation c d j w) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (past_mono h)
    fun _ _ _ => div_nonneg (abs_nonneg _) (v_pos hd hs _).le

theorem D_bound (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) (j : ℕ) (w : Sample d) :
    |D c d j w| ≤ variation c d j w := by
  unfold D variation
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact Finset.sum_le_sum fun _ _ => by rw [abs_div, abs_of_pos (v_pos hd hs _)]

theorem lost_update (c : ℝ) (i : Fin n) (w : Sample d) (a : Fin (d i)) :
    lost c d i (update w i a) = hit c (U c d i w) (d i) a := by
  rw [lost, U_known c (update_agree i w a), update_self]

theorem F_update (c : ℝ) (i : Fin n) (w : Sample d) (a : Fin (d i)) :
    F c d (i.val+1) (update w i a) = F c d i w - hit c (U c d i w) (d i) a := by
  rw [F_step, lost_update, F_known c d i (update_agree i w a)]

theorem mean_hit (c : ℝ) (hd : ∀ i, 2 ≤ d i) (i : Fin n) (w : Sample d) :
    (𝔼 a : Fin (d i), hit c (U c d i w) (d i) a) =
      (∫ x in U c d i w, actual c (d i) x) / d i := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, sum_hit c
    (lt_of_lt_of_le (by decide) (hd i)) (U_subset ..) (U_measurable ..)]

theorem condExp_hit (c : ℝ) (hd : ∀ i, 2 ≤ d i) (i : Fin n) :
    (law d)[lost c d i | filtration d i] =ᵐ[law d]
      fun w => (∫ x in U c d i w, actual c (d i) x) / d i := by
  have hf : Known (i.val+1) (lost c d i) := fun _ _ h => by
    rw [lost, lost, U_known c (h.mono (Nat.le_succ _)), h i (Nat.lt_succ_self _)]
  filter_upwards [condExp_eq_avg hd i hf] with w hw
  simp only [hw, avg, lost_update, mean_hit c hd]

theorem conditional_F (c : ℝ) (hd : ∀ i, 2 ≤ d i) (i : Fin n) (w : Sample d) :
    avg i (F c d (i.val+1)) w = fac (2*c) (d i) * F c d i w + delta c d i w := by
  have : NeZero (d i) := ⟨by have := hd i; omega⟩
  simp only [avg, F_update, Finset.expect_sub_distrib, Fintype.expect_const,
    mean_hit c hd]
  unfold delta drift F fac
  ring

theorem condExp_F (c : ℝ) (hd : ∀ i, 2 ≤ d i) (i : Fin n) :
    (law d)[F c d (i.val+1) | filtration d i] =ᵐ[law d]
      fun w => fac (2*c) (d i) * F c d i w + delta c d i w :=
  (condExp_eq_avg hd i (F_known c d _)).trans (ae_of_all _ (conditional_F c hd i))

end PrimeGrid.General
end
