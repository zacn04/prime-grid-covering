module
public import PrimeGrid.Cells
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Finite product model and history

The image of each coordinate is `Fin (d i)`. The uniform law on the entire
finite type equals the product of the digit laws by `law_eq_pi`.
The filter in `past` freezes every prefix at time n. In both sums the term
at index i uses `V d (i.val + 1)`, including the factor for that digit.
-/

@[expose] public section

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid

variable {n : ℕ}

abbrev Sample (d : Fin n → ℕ) := (i : Fin n) → Fin (d i)
abbrev law (d : Fin n → ℕ) : Measure (Sample d) := uniformOn univ
abbrev digit (p : ℕ) : Measure (Fin p) := uniformOn univ

def past (n j : ℕ) := Finset.univ.filter fun i : Fin n => i.val < j

def U (d : Fin n → ℕ) (j : ℕ) (w : Sample d) : Set ℝ :=
  Icc 0 1 \ ⋃ i ∈ past n j, cell (d i) (w i)

def F (d : Fin n → ℕ) (j : ℕ) (w : Sample d) := volume.real (U d j w)
def factor (p : ℕ) : ℝ := 1 - 1 / (p : ℝ)
def V (d : Fin n → ℕ) (j : ℕ) := ∏ i ∈ past n j, factor (d i)
def b (d : Fin n → ℕ) (j : ℕ) :=
  ∑ i ∈ past n j, 1 / (2 * (d i : ℝ) ^ 2 * V d (i.val + 1))
def A (d : Fin n → ℕ) (j : ℕ) :=
  ∑ i ∈ past n j, 1 / ((d i : ℝ) * (d i - 1 : ℝ) * V d (i.val + 1))
def M (d : Fin n → ℕ) (j : ℕ) (w : Sample d) := F d j w / V d j - b d j
def err (d : Fin n → ℕ) (j : ℕ) (w : Sample d) := |F d j w / V d j - 1| ^ 2
def peak (f : ℕ → ℝ) (j : ℕ) :=
  (Finset.range (j + 1)).sup' Finset.nonempty_range_add_one f
def maxErr (d : Fin n → ℕ) (w : Sample d) := peak (fun j => err d j w) n

variable {d : Fin n → ℕ}

theorem sample_nonempty (hd : ∀ i, 2 ≤ d i) : Nonempty (Sample d) :=
  ⟨fun i => ⟨0, lt_of_lt_of_le (by decide) (hd i)⟩⟩

theorem law_eq_pi :
    law d = Measure.pi (fun i => digit (d i)) := by
  refine Measure.ext_of_singleton fun w => ?_
  rw [Measure.pi_singleton]
  simp only [law, digit, uniformOn_univ, Measure.count_singleton, one_div, Sample,
    Fintype.card_pi, Nat.cast_prod]
  exact ENNReal.prod_inv_distrib fun _ _ _ _ _ => Or.inr (by finiteness)

theorem integral_law [Nonempty (Sample d)] (f : Sample d → ℝ) :
    ∫ w, f w ∂law d = 𝔼 w, f w := by
  rw [integral_fintype Integrable.of_finite, Fintype.expect_eq_sum_div_card]
  simp [Measure.real, law, uniformOn_univ, div_eq_mul_inv, mul_comm, Finset.mul_sum]

@[simp] theorem mem_past {i : Fin n} {j : ℕ} : i ∈ past n j ↔ i.val < j := by simp [past]

@[simp] theorem past_zero : past n 0 = ∅ := by ext; simp

@[simp] theorem past_all : past n n = Finset.univ := by ext i; simp [i.isLt]

theorem past_step (i : Fin n) : past n (i.val + 1) = insert i (past n i.val) := by
  ext k
  simp only [mem_past, Finset.mem_insert, Fin.ext_iff]
  omega

theorem past_mono {j k : ℕ} (h : j ≤ k) : past n j ⊆ past n k :=
  fun _ hi => mem_past.mpr ((mem_past.mp hi).trans_le h)

theorem factor_pos {p : ℕ} (hp : 2 ≤ p) : 0 < factor p :=
  sub_pos.mpr (by rw [one_div]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp))

theorem V_pos (hd : ∀ i, 2 ≤ d i) (j : ℕ) : 0 < V d j :=
  Finset.prod_pos fun i _ => factor_pos (hd i)

theorem V_step (d : Fin n → ℕ) (i : Fin n) :
    V d (i.val + 1) = V d i * factor (d i) := by
  simp [V, past_step, mul_comm]

theorem b_step (d : Fin n → ℕ) (i : Fin n) :
    b d (i.val + 1) = b d i + 1 / (2 * (d i : ℝ) ^ 2 * V d (i.val + 1)) := by
  simp [b, past_step, add_comm]

theorem A_step (d : Fin n → ℕ) (i : Fin n) :
    A d (i.val + 1) = A d i + 1 / ((d i : ℝ) * (d i - 1 : ℝ) * V d (i.val + 1)) := by
  simp [A, past_step, add_comm]

theorem b_mono (hd : ∀ i, 2 ≤ d i) : Monotone (b d) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (past_mono h) fun i _ _ =>
    by have := V_pos hd (i.val + 1); positivity

theorem b_nonneg (hd : ∀ i, 2 ≤ d i) (j : ℕ) : 0 ≤ b d j :=
  by simpa [b] using b_mono hd (Nat.zero_le j)

theorem U_subset (d : Fin n → ℕ) (j : ℕ) (w : Sample d) : U d j w ⊆ Icc 0 1 :=
  sdiff_subset

theorem U_measurable (d : Fin n → ℕ) (j : ℕ) (w : Sample d) : MeasurableSet (U d j w) :=
  measurableSet_Icc.diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    measurable_cell _ _)

theorem U_finite (d : Fin n → ℕ) (j : ℕ) (w : Sample d) : volume (U d j w) ≠ ∞ :=
  finite_unit (U_subset d j w)

theorem F_nonneg (d : Fin n → ℕ) (j : ℕ) (w : Sample d) : 0 ≤ F d j w :=
  measureReal_nonneg

@[simp] theorem F_zero (d : Fin n → ℕ) (w : Sample d) : F d 0 w = 1 := by
  simp [F, U, Real.volume_real_Icc]

@[simp] theorem M_zero (d : Fin n → ℕ) (w : Sample d) : M d 0 w = 1 := by
  simp [M, b, V]

theorem tail_subset (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (i : Fin n) (w : Sample d) :
    tail (d i) ⊆ U d i w := by
  intro x hx
  have hp : (2 : ℝ) ≤ d i := by exact_mod_cast hd i
  have h : 1 / (2 * (d i : ℝ)) ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
  refine ⟨⟨le_trans (by linarith) hx.1.le, hx.2⟩, ?_⟩
  simp only [mem_iUnion, mem_past, not_exists]
  exact fun k hk => tail_avoids (hd k) (hs (show k < i from hk)) (w k) hx

theorem F_step (d : Fin n → ℕ) (i : Fin n) (w : Sample d) :
    F d (i.val + 1) w = F d i w - hit (U d i w) (d i) (w i) := by
  have he : U d (i.val + 1) w = U d i w \ cell (d i) (w i) := by
    simp only [U, past_step, Finset.set_biUnion_insert]
    grind
  rw [F, he]
  exact eq_sub_of_add_eq (measureReal_sdiff_add_inter (measurable_cell _ _) (U_finite d i w))

def Agree (j : ℕ) (w v : Sample d) := ∀ i : Fin n, i.val < j → w i = v i

def Known (j : ℕ) (f : Sample d → ℝ) := ∀ ⦃w v⦄, Agree j w v → f w = f v

theorem U_known {j : ℕ} {w v : Sample d} (h : Agree j w v) : U d j w = U d j v := by
  unfold U
  congr 1
  exact iUnion₂_congr fun i hi => by rw [h i (mem_past.mp hi)]

theorem F_known (d : Fin n → ℕ) (j : ℕ) : Known j (F d j) :=
  fun _ _ h => congrArg volume.real (U_known h)

theorem M_known (d : Fin n → ℕ) (j : ℕ) : Known j (M d j) :=
  fun _ _ h => by rw [M, M, F_known d j h]

/-- Precisely the unions of fibers of the first j coordinates. -/
@[instance_reducible] def history (d : Fin n → ℕ) (j : ℕ) : MeasurableSpace (Sample d) where
  MeasurableSet' s := ∀ ⦃w v⦄, Agree j w v → (w ∈ s ↔ v ∈ s)
  measurableSet_empty := fun _ _ _ => Iff.rfl
  measurableSet_compl _ hs := fun _ _ h => not_congr (hs h)
  measurableSet_iUnion _ hf := fun _ _ h => by
    simp only [mem_iUnion]
    exact exists_congr fun i => hf i h

theorem Agree.mono {j k : ℕ} {w v : Sample d} (h : Agree j w v) (hk : k ≤ j) :
    Agree k w v := fun i hi => h i (hi.trans_le hk)

def filtration (d : Fin n → ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (Sample d)) where
  seq := history d
  mono' := fun _ _ hj _ hs _ _ h => hs (h.mono hj)
  le' := fun _ _ _ => Set.to_countable _ |>.measurableSet

theorem Known.meas {j : ℕ} {f : Sample d → ℝ} (h : Known j f) :
    Measurable[filtration d j] f :=
  fun _ _ _ _ hw => by simp only [mem_preimage, h hw]

theorem F_meas (d : Fin n → ℕ) (j : ℕ) : Measurable[filtration d j] (F d j) :=
  (F_known d j).meas

def X (d : Fin n → ℕ) (j : ℕ) (w : Sample d) := F d j w / V d j

theorem corrected (d : Fin n → ℕ) (j : ℕ) (w : Sample d) :
    M d j w = X d j w - b d j := rfl

theorem X_meas (d : Fin n → ℕ) (j : ℕ) :
    Measurable[filtration d j] (X d j) := (F_meas d j).div_const _

theorem M_square_integrable [Nonempty (Sample d)] (j : ℕ) :
    Integrable (fun w => M d j w ^ 2) (law d) := Integrable.of_finite

theorem maxErr_integrable [Nonempty (Sample d)] : Integrable (maxErr d) (law d) :=
  Integrable.of_finite

theorem frozen (d : Fin n → ℕ) {j : ℕ} (hj : n ≤ j) : M d (j + 1) = M d j := by
  have h : past n (j + 1) = past n j := by ext i; simp only [mem_past]; omega
  funext w
  simp only [M, F, U, V, b, h]

end PrimeGrid
end
