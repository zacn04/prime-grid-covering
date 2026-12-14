module
public import PrimeGrid.Cells
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Data.Int.Interval

/-!
# Covering multiplicity on the full lattice
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General


def k (c : ℝ) : ℕ := ⌊2 * c⌋₊
def beta (c : ℝ) : ℝ := 2 * c - k c

theorem k_le {c : ℝ} (hc : 0 < c) : (k c : ℝ) ≤ 2 * c :=
  Nat.floor_le (by positivity)

theorem beta_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ beta c := sub_nonneg.mpr (k_le hc)

theorem beta_lt (c : ℝ) : beta c < 1 := by
  unfold beta k
  linarith [Nat.lt_floor_add_one (2 * c)]

def lattice (c y : ℝ) := Finset.Icc ⌈y - c⌉ ⌊y + c⌋
def openLattice (c y : ℝ) := Finset.Ioo ⌊y - c⌋ ⌈y + c⌉
def g (c y : ℝ) : ℝ := (lattice c y).card
def h (c y : ℝ) : ℝ := g c y - 2 * c

theorem mem_lattice {z : ℤ} {c y : ℝ} :
    z ∈ lattice c y ↔ |y - z| ≤ c := by
  rw [lattice, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem mem_openLattice {z : ℤ} {c y : ℝ} :
    z ∈ openLattice c y ↔ |y - z| < c := by
  rw [openLattice, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil, abs_lt]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- Strict coverage has this lower bound even on the discontinuities. -/
theorem open_card {c : ℝ} (hb : 0 < beta c) (y : ℝ) :
    k c ≤ (openLattice c y).card := by
  rw [openLattice, Int.card_Ioo]
  have hz : (k c : ℤ) < ⌈y + c⌉ - ⌊y - c⌋ := by
    apply Int.cast_lt (R := ℝ) |>.mp
    push_cast
    unfold beta at hb
    linarith [Int.le_ceil (y+c), Int.floor_le (y-c)]
  omega

theorem g_eq {c : ℝ} (hc : 0 < c) (y : ℝ) :
    g c y = (⌊y + c⌋ : ℝ) + 1 - ⌈y - c⌉ := by
  have hi : ⌈y - c⌉ ≤ ⌊y + c⌋ + 1 := by
    rw [Int.ceil_le, Int.cast_add, Int.cast_one]
    linarith [Int.lt_floor_add_one (y+c)]
  unfold g lattice
  exact_mod_cast Int.card_Icc_of_le _ _ hi

theorem measurable_g (c : ℝ) : Measurable (g c) := by
  unfold g lattice
  simp only [Int.card_Icc]
  fun_prop

theorem periodic_g (c : ℝ) : Function.Periodic (g c) 1 := by
  intro y
  simp only [g, lattice, Int.card_Icc, show y + 1 + c = y + c + 1 by ring,
    show y + 1 - c = y - c + 1 by ring, Int.ceil_add_one, Int.floor_add_one]
  congr 2
  ring

theorem g_nonneg (c y : ℝ) : 0 ≤ g c y := Nat.cast_nonneg _

theorem abs_h {c : ℝ} (hc : 0 < c) (y : ℝ) : |h c y| ≤ 1 := by
  rw [h, g_eq hc, abs_le]
  constructor <;> linarith [Int.ceil_lt_add_one (y-c), Int.lt_floor_add_one (y+c),
    Int.le_ceil (y-c), Int.floor_le (y+c)]

theorem g_bound {c : ℝ} (hc : 0 < c) (y : ℝ) : g c y ≤ 2*c+1 := by
  have hh := (abs_le.mp (abs_h hc y)).2
  unfold h at hh
  linarith

theorem g_values {c : ℝ} (hc : 0 < c) (y : ℝ) :
    g c y = k c ∨ g c y = k c + 1 := by
  have lo : (k c : ℝ) < g c y + 1 := by
    rw [g_eq hc]
    linarith [k_le hc, Int.ceil_lt_add_one (y-c), Int.lt_floor_add_one (y+c)]
  have hi : g c y < (k c : ℝ) + 2 := by
    have ht := beta_lt c
    unfold beta at ht
    linarith [g_bound hc y]
  unfold g at *
  norm_cast at *
  omega

theorem h_ae {c : ℝ} (hc : 0 < c) :
    h c =ᵐ[volume] fun y => Int.fract (y-c) - Int.fract (y+c) := by
  have hz : ∀ᵐ y : ℝ ∂volume, Int.fract (y-c) ≠ 0 := by
    apply ae_iff.mpr
    apply measure_mono_null (t := range fun z : ℤ => (z : ℝ) + c) _ ((countable_range _).measure_zero _)
    intro y hy
    obtain ⟨z,hz⟩ := Int.fract_eq_zero_iff.mp (not_not.mp hy)
    exact ⟨z, by linarith⟩
  filter_upwards [hz] with y hy
  rw [h, g_eq hc, Int.ceil_eq_add_one_sub_fract hy]
  linarith [Int.floor_add_fract (y+c)]

theorem h_ae_zero {c : ℝ} (hc : 0 < c) (hb : beta c = 0) :
    h c =ᵐ[volume] 0 := by
  filter_upwards [h_ae hc] with y hy
  unfold beta at hb
  rw [hy, show y + c = (y-c) + k c by linarith, Int.fract_add_natCast, sub_self]
  rfl

theorem g_integer {c : ℝ} (hc : 0 < c) (hb : beta c = 0) :
    ∀ᵐ y : ℝ ∂volume, g c y = k c := by
  filter_upwards [h_ae_zero hc hb] with y hy
  change g c y - 2 * c = 0 at hy
  unfold beta at hb
  linarith

theorem bounded_interval {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  apply intervalIntegrable_iff.mpr
  apply IntegrableOn.of_bound (measure_Ioc_lt_top) hf.aestronglyMeasurable C
  exact Eventually.of_forall fun x => by simpa using hC x

theorem h_int {c : ℝ} (hc : 0 < c) (a b : ℝ) : IntervalIntegrable (h c) volume a b :=
  bounded_interval ((measurable_g c).sub measurable_const) (abs_h hc) a b

private theorem fract_int (a b c : ℝ) :
    IntervalIntegrable (fun x => Int.fract (x+c)) volume a b := by
  apply bounded_interval (measurable_id.add_const c).fract (C := 1)
  intro x
  rw [Int.abs_fract]
  exact (Int.fract_lt_one _).le

theorem h_mean {c : ℝ} (hc : 0 < c) : (∫ x in (0:ℝ)..1, h c x) = 0 := by
  have hp : Function.Periodic (Int.fract : ℝ → ℝ) 1 := Int.fract_add_one
  rw [intervalIntegral.integral_congr_ae (g := fun y => Int.fract (y-c) - Int.fract (y+c))
    ((h_ae hc).mono fun _ hy _ => hy)]
  simp only [sub_eq_add_neg _ c]
  rw [intervalIntegral.integral_sub (fract_int 0 1 (-c)) (fract_int 0 1 c),
    intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_add_right,
    zero_add, zero_add, add_comm 1, add_comm 1, hp.intervalIntegral_add_eq (-c) c, sub_self]

theorem g_mean {c : ℝ} (hc : 0 < c) : (∫ x in (0:ℝ)..1, g c x) = 2*c := by
  have hi := bounded_interval (measurable_g c) (fun y => by
    rw [abs_of_nonneg (g_nonneg c y)]
    exact g_bound hc y) 0 1
  have hm := h_mean hc
  unfold h at hm
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, one_smul] at hm
  exact sub_eq_zero.mp hm

def osc (c : ℝ) : ℝ := if beta c = 0 then 0 else 1

theorem osc_nonneg (c : ℝ) : 0 ≤ osc c := by unfold osc; split <;> norm_num

theorem interval_bound {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    |∫ x in u..v, h c x| ≤ osc c := by
  unfold osc
  split
  · rename_i hb
    rw [intervalIntegral.integral_congr_ae (g := fun _ => (0:ℝ))
       ((h_ae_zero hc hb).mono fun _ hy _ => hy), intervalIntegral.integral_zero, abs_zero]
  · have hp : Function.Periodic (h c) 1 := fun x => by simp only [h, periodic_g c x]
    let m := ⌊v-u⌋
    rw [← intervalIntegral.integral_add_adjacent_intervals (h_int hc u (u + m • (1:ℝ)))
      (h_int hc _ v), hp.intervalIntegral_add_zsmul_eq m u (h_int hc),
      hp.intervalIntegral_add_eq u 0, zero_add, h_mean hc, smul_zero, zero_add]
    have hl := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := u + m • (1:ℝ)) (b := v) (C := 1) (f := h c)
      (fun x _ => by simpa using abs_h hc x)
    rw [Real.norm_eq_abs, zsmul_eq_mul, mul_one, one_mul] at hl
    rw [zsmul_eq_mul, mul_one]
    apply hl.trans
    rw [abs_le]
    unfold m
    constructor <;> linarith [Int.floor_le (v-u), Int.lt_floor_add_one (v-u)]

theorem periodic_discrepancy {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : 0 < p) (u v : ℝ) :
    |∫ x in u..v, h c (p*x)| ≤ osc c / p := by
  rw [intervalIntegral.integral_comp_mul_left _ (by positivity : (p:ℝ) ≠ 0), smul_eq_mul,
    abs_mul, abs_of_pos (by positivity : 0 < (p : ℝ)⁻¹), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (interval_bound hc _ _) (by positivity)

end PrimeGrid.General
end
