module
public import PrimeGrid.General.Lattice

/-!
# Clipped cells and their exact finite averages
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

def cell (c : ℝ) (p a : ℕ) : Set ℝ :=
  Icc (((a : ℝ) - c) / p) (((a : ℝ) + c) / p) ∩ Icc 0 1

def hit (c : ℝ) (U : Set ℝ) (p a : ℕ) := volume.real (U ∩ cell c p a)

def choices (c : ℝ) (p : ℕ) (x : ℝ) :=
  Finset.univ.filter fun a : Fin p => |p*x - a.val| ≤ c

def strictChoices (c : ℝ) (p : ℕ) (x : ℝ) :=
  Finset.univ.filter fun a : Fin p => |p*x - a.val| < c

def actual (c : ℝ) (p : ℕ) (x : ℝ) : ℝ := (choices c p x).card

theorem measurable_cell (c : ℝ) (p a : ℕ) : MeasurableSet (cell c p a) :=
  measurableSet_Icc.inter measurableSet_Icc

theorem finite_hit (c : ℝ) (U : Set ℝ) (p a : ℕ) : volume (U ∩ cell c p a) ≠ ∞ :=
  finite_unit fun _ hx => hx.2.2

theorem mem_cell {p : ℕ} (hp : 0 < p) {c x : ℝ} {a : ℕ} :
    x ∈ cell c p a ↔ |p*x - a| ≤ c ∧ x ∈ Icc (0:ℝ) 1 := by
  have hp' : (0:ℝ) < p := by positivity
  simp only [cell, mem_inter_iff, mem_Icc, div_le_iff₀ hp', le_div_iff₀ hp', abs_le]
  apply and_congr_left'
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem hit_bound {c : ℝ} (hc : 0 < c) (U : Set ℝ) (p a : ℕ) :
    hit c U p a ≤ 2*c / p := by
  refine (measureReal_mono (μ := volume) (show U ∩ cell c p a ⊆
    Icc (((a:ℝ)-c)/p) (((a:ℝ)+c)/p) from fun _ hx => hx.2.1)
    isCompact_Icc.measure_lt_top.ne).trans ?_
  rw [Real.volume_real_Icc, ← sub_div, show (a:ℝ)+c-(a-c) = 2*c by ring, max_eq_left (by positivity)]

private def ix {p : ℕ} (a : Fin p) : ℤ := a.val

private theorem ix_inj {p : ℕ} : Function.Injective (ix (p:=p)) :=
  fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)

theorem actual_le (c : ℝ) (p : ℕ) (x : ℝ) : actual c p x ≤ g c (p*x) := by
  unfold actual g
  rw [← Finset.card_image_of_injective _ ix_inj]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
  simpa [mem_lattice, ix] using (Finset.mem_filter.mp ha).2

private theorem allowed {p : ℕ} {c x : ℝ} (hl : c < p*x) (hr : p*x < (p:ℝ) - c)
    {z : ℤ} (hz : |p*x - z| ≤ c) : ∃ a : Fin p, ix a = z := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hz
  have h₀ : 0 < z := by exact_mod_cast (show 0 < (z:ℝ) by linarith)
  have h₃ : z < p := by exact_mod_cast (show (z:ℝ) < p by linarith)
  exact ⟨⟨z.toNat, by omega⟩, Int.toNat_of_nonneg h₀.le⟩

theorem actual_eq {p : ℕ} {c x : ℝ} (hl : c < p*x) (hr : p*x < (p:ℝ) - c) :
    actual c p x = g c (p*x) := by
  apply le_antisymm (actual_le ..)
  unfold g actual
  rw [← Finset.card_image_of_injective (choices ..) ix_inj]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro z hz
  have hm := mem_lattice.mp hz
  obtain ⟨a,rfl⟩ := allowed hl hr hm
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [ix] using hm⟩, rfl⟩

theorem strict_count {p : ℕ} {c x : ℝ} (hb : 0 < beta c)
    (hl : c < p*x) (hr : p*x < (p:ℝ) - c) :
    k c ≤ (strictChoices c p x).card := by
  apply (open_card hb (p*x)).trans
  rw [← Finset.card_image_of_injective (strictChoices ..) ix_inj]
  apply Finset.card_le_card
  intro z hz
  have hm := mem_openLattice.mp hz
  obtain ⟨a,rfl⟩ := allowed hl hr hm.le
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by simpa [ix] using hm⟩, rfl⟩

theorem actual_sum (c : ℝ) (p : ℕ) (x : ℝ) :
    actual c p x = ∑ a : Fin p, if |p*x - a.val| ≤ c then 1 else 0 :=
  (Finset.sum_boole _ _).symm

theorem measurable_actual (c : ℝ) (p : ℕ) : Measurable (actual c p) := by
  simp_rw [funext (actual_sum c p)]
  apply Finset.measurable_fun_sum
  intro a _
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    measurable_const measurable_const

theorem actual_int {c : ℝ} (hc : 0 < c) {U : Set ℝ} (hU : U ⊆ Icc 0 1) (p : ℕ) :
    IntegrableOn (actual c p) U := by
  apply IntegrableOn.of_bound (finite_unit hU).lt_top
    (measurable_actual c p).aestronglyMeasurable (2*c+1)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ actual c p x from Nat.cast_nonneg _)]
  exact (actual_le ..).trans (g_bound hc _)

theorem sum_hit (c : ℝ) {p : ℕ} (hp : 0 < p) {U : Set ℝ} (hu : U ⊆ Icc 0 1)
    (hm : MeasurableSet U) :
    ∑ a : Fin p, hit c U p a = ∫ x in U, actual c p x := by
  classical
  have he (x : ℝ) (hx : x ∈ U) : actual c p x =
      ∑ a : Fin p, (cell c p a).indicator (fun _ => (1:ℝ)) x := by
    rw [actual_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [Set.indicator, mem_cell hp, hu hx]
  have hi (a : Fin p) (_ : a ∈ Finset.univ) :
      Integrable ((cell c p a).indicator (fun _ => (1:ℝ))) (volume.restrict U) :=
    ((integrableOn_const (C := (1:ℝ)) (finite_unit hu))).indicator (measurable_cell ..)
  rw [setIntegral_congr_fun hm he, integral_finsetSum _ hi]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_indicator (measurable_cell ..), Measure.restrict_restrict (measurable_cell ..),
    inter_comm, setIntegral_const, smul_eq_mul, mul_one]
  rfl

def strips (c : ℝ) (p : ℕ) : Set ℝ := Icc 0 (c/p) ∪ Icc (1-c/p) 1

theorem strips_bound {c : ℝ} (hc : 0 < c) (p : ℕ) :
    volume.real (strips c p) ≤ 2*c/p := by
  apply (measureReal_union_le ..).trans
  rw [Real.volume_real_Icc, Real.volume_real_Icc, sub_zero, sub_sub_cancel,
    max_eq_left (by positivity)]
  exact le_of_eq (by ring)

theorem off_strips {p : ℕ} (hp : 0 < p) {x c : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hn : x ∉ strips c p) : actual c p x = g c (p*x) := by
  have hl : c/p < x := lt_of_not_ge fun h => hn (Or.inl ⟨hx.1,h⟩)
  have hr : x < 1-c/p := lt_of_not_ge fun h => hn (Or.inr ⟨h,hx.2⟩)
  have hp' : (0:ℝ) < p := by positivity
  apply actual_eq
  · linarith [(div_lt_iff₀ hp').mp hl]
  · linarith [(div_lt_iff₀ hp').mp (show c/p < 1-x by linarith)]

theorem actual_difference {c : ℝ} (hc : 0 < c) (p : ℕ) (x : ℝ) :
    |actual c p x - g c (p*x)| ≤ 2*c+1 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (actual_le ..))]
  linarith [g_bound hc (p*x), show 0 ≤ actual c p x from Nat.cast_nonneg _]

def edge (c : ℝ) := 2*c*(2*c+1)

theorem edge_pos {c : ℝ} (hc : 0 < c) : 0 < edge c := by unfold edge; positivity

theorem strip_error {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : 0 < p)
    {U : Set ℝ} (hu : U ⊆ Icc 0 1) (hm : MeasurableSet U) :
    |∫ x in U, actual c p x - g c (p*x)| ≤ edge c/p := by
  have hs : MeasurableSet (strips c p) := measurableSet_Icc.union measurableSet_Icc
  have hb := (integrableOn_const (C := 2*c+1) (finite_unit hu)).indicator hs
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hb ?_).trans ?_
  · filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_eq_abs]
    by_cases h : x ∈ strips c p
    · rw [indicator_of_mem h]
      exact actual_difference hc _ _
    · rw [indicator_of_notMem h, off_strips hp (hu hx) h, sub_self, abs_zero]
  · rw [integral_indicator hs, Measure.restrict_restrict hs, setIntegral_const, smul_eq_mul]
    have hf : volume (strips c p) ≠ ∞ := (isCompact_Icc.union isCompact_Icc).measure_lt_top.ne
    apply (mul_le_mul_of_nonneg_right ((measureReal_mono inter_subset_left hf).trans
      (strips_bound hc p)) (by positivity : 0 ≤ 2*c+1)).trans
    unfold edge
    exact le_of_eq (by ring)

end PrimeGrid.General
end
