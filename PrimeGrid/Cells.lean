module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Closed deletion intervals

The difference of successive cuts measures a half-open cell. In `hit_cut`, the
Lebesgue-null singleton at its left endpoint permits the original closed cell.
The last cut misses exactly `tail d` when the hypotheses of `sum_hit` hold.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace PrimeGrid

/-- The original closed cell, clipped on both sides. -/
def cell (d a : ℕ) : Set ℝ :=
  Icc (((a : ℝ) - 1 / 2) / d) (((a : ℝ) + 1 / 2) / d) ∩ Icc (0 : ℝ) 1

def tail (d : ℕ) : Set ℝ := Ioc (1 - 1 / (2 * (d : ℝ))) 1

def hit (U : Set ℝ) (d a : ℕ) := volume.real (U ∩ cell d a)

theorem finite_unit {U : Set ℝ} (h : U ⊆ Icc 0 1) : volume U ≠ ∞ :=
  measure_ne_top_of_subset h isCompact_Icc.measure_lt_top.ne

theorem measurable_cell (d a : ℕ) : MeasurableSet (cell d a) :=
  measurableSet_Icc.inter measurableSet_Icc

theorem hit_nonneg (U : Set ℝ) (d a : ℕ) : 0 ≤ hit U d a := measureReal_nonneg

theorem hit_le (U : Set ℝ) {d : ℕ} (hd : 2 ≤ d) (a : ℕ) : hit U d a ≤ 1 / (d : ℝ) := by
  have h : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine (measureReal_mono (μ := volume) (s₁ := U ∩ cell d a)
    (fun _ hx => hx.2.1) (s₂ := Icc (((a : ℝ) - 1 / 2) / d) (((a : ℝ) + 1 / 2) / d))
    isCompact_Icc.measure_lt_top.ne).trans ?_
  rw [Real.volume_real_Icc, max_le_iff]
  exact ⟨by field_simp; linarith, by positivity⟩

theorem tail_vol {d : ℕ} (hd : 2 ≤ d) : volume.real (tail d) = 1 / (2 * (d : ℝ)) := by
  rw [tail, Real.volume_real_Ioc, sub_sub_cancel, max_eq_left (by positivity)]

theorem tail_avoids {q d : ℕ} (hq : 2 ≤ q) (hqd : q < d) (a : Fin q) {x : ℝ}
    (hx : x ∈ tail d) : x ∉ cell q a := by
  have h : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have h' : (q : ℝ) < d := by exact_mod_cast hqd
  have ha : (a.val : ℝ) + 1 ≤ q := by exact_mod_cast a.isLt
  have hi : ((a.val : ℝ) + 1 / 2) / q ≤ 1 - 1 / (2 * (q : ℝ)) := by field_simp; linarith
  have hj : 1 / (2 * (d : ℝ)) < 1 / (2 * (q : ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  exact fun hc => (not_lt_of_ge hc.1.2) (lt_trans (by linarith) hx.1)

private def cut (U : Set ℝ) (d k : ℕ) :=
  volume.real (U ∩ Iic (((k : ℝ) - 1 / 2) / d))

private theorem hit_cut {U : Set ℝ} (hu : U ⊆ Icc 0 1) (d k : ℕ) :
    hit U d k = cut U d (k + 1) - cut U d k := by
  let l := ((k : ℝ) - 1 / 2) / d
  let r := ((k : ℝ) + 1 / 2) / d
  have hl : l ≤ r := div_le_div_of_nonneg_right (by linarith) (by positivity)
  have he : U ∩ cell d k = U ∩ Icc l r :=
    Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hu h.1⟩⟩
  have hd : (U ∩ Iic r) \ Iic l = U ∩ Ioc l r := by ext; simp; tauto
  have hi : (U ∩ Iic r) ∩ Iic l = U ∩ Iic l :=
    Set.ext fun _ => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_trans h.2 hl⟩, h.2⟩⟩
  have h := measureReal_sdiff_add_inter (measurableSet_Iic (a := l))
    (finite_unit (show U ∩ Iic r ⊆ Icc 0 1 from inter_subset_left.trans hu))
  rw [hd, hi, measureReal_congr (Filter.EventuallyEqSet.inter (Filter.EventuallyEq.refl _ _)
    (Ioc_ae_eq_Icc (a := l) (b := r)))] at h
  have hr : (((k + 1 : ℕ) : ℝ) - 1 / 2) / d = r := by unfold r; push_cast; ring
  rw [hit, he, cut, hr, cut]
  exact eq_sub_of_add_eq h

/-- The upper half-cell is uncovered. All shared endpoints have zero mass. -/
theorem sum_hit {U : Set ℝ} (hu : U ⊆ Icc 0 1) {d : ℕ} (hd : 2 ≤ d)
    (ht : tail d ⊆ U) :
    ∑ a : Fin d, hit U d a = volume.real U - 1 / (2 * (d : ℝ)) := by
  have h : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have h0 : U ∩ Iic (((0 : ℕ) - (1 / 2 : ℝ)) / d) = ∅ := by
    exact eq_empty_iff_forall_notMem.mpr fun x hx =>
      (not_lt_of_ge (le_trans (hu hx.1).1 hx.2))
        (div_neg_of_neg_of_pos (by norm_num) h)
  have he : U \ Iic (1 - 1 / (2 * (d : ℝ))) = tail d :=
    Set.ext fun x => ⟨fun hx => ⟨lt_of_not_ge hx.2, (hu hx.1).2⟩,
      fun hx => ⟨ht hx, not_le.mpr hx.1⟩⟩
  have hr : ((d : ℝ) - 1 / 2) / d = 1 - 1 / (2 * (d : ℝ)) := by field_simp
  have hs := measureReal_sdiff_add_inter (measurableSet_Iic (a := 1 - 1 / (2 * (d : ℝ))))
    (finite_unit hu)
  rw [he, tail_vol hd] at hs
  simp_rw [hit_cut hu]
  rw [Fin.sum_univ_eq_sum_range (fun k => cut U d (k + 1) - cut U d k),
    Finset.sum_range_sub, cut, hr, cut, h0, measureReal_empty, sub_zero]
  linarith

end PrimeGrid
end
