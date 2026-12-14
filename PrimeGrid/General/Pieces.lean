module
public import PrimeGrid.General.Cells

/-!
# Interval components and the deterministic discrepancy estimate
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

/-- Includes all endpoint conventions. A degenerate interval may be a singleton. -/
def Piece (s : Set ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ b ∧ Ioo a b ⊆ s ∧ s ⊆ Icc a b

def Pieces (U : Set ℝ) (S : Finset (Set ℝ)) : Prop :=
  (∀ s ∈ S, Piece s) ∧ (S : Set (Set ℝ)).PairwiseDisjoint id ∧ ⋃₀ (S : Set (Set ℝ)) = U

def Few (U : Set ℝ) (m : ℕ) : Prop :=
  ∃ S : Finset (Set ℝ), Pieces U S ∧ S.card ≤ m

/-- Minimal number of disjoint real intervals needed to represent U. Used only with
a proof that U admits such a finite decomposition. -/
def components (U : Set ℝ) : ℕ := sInf {m | Few U m}

variable {U T s : Set ℝ} {m n : ℕ}

theorem Few.minimal (h : Few U m) : components U ≤ m :=
  Nat.sInf_le (s := {m | Few U m}) h

theorem Few.attained (h : Few U m) : Few U (components U) :=
  Nat.sInf_mem (s := {m | Few U m}) ⟨m,h⟩

theorem Piece.one (h : Piece U) : Few U 1 := by
  classical
  exact ⟨{U}, by simp [Pieces, h]⟩

theorem few_empty (m : ℕ) : Few ∅ m := ⟨∅, by simp [Pieces]⟩

theorem Few.union (hU : Few U m) (hT : Few T n) (hd : Disjoint U T) :
    Few (U ∪ T) (m+n) := by
  classical
  obtain ⟨A,⟨ha,hpa,rfl⟩,hca⟩ := hU
  obtain ⟨B,⟨hb,hpb,rfl⟩,hcb⟩ := hT
  refine ⟨A ∪ B, ⟨?_, ?_, by rw [Finset.coe_union, sUnion_union]⟩,
    (Finset.card_union_le ..).trans (Nat.add_le_add hca hcb)⟩
  · exact fun s hs => (Finset.mem_union.mp hs).elim (ha s) (hb s)
  · rw [Finset.coe_union]
    exact hpa.union hpb fun _ hi _ hj _ =>
      hd.mono (subset_sUnion_of_mem hi) (subset_sUnion_of_mem hj)

theorem Piece.meas (h : Piece s) : MeasurableSet s := by
  obtain ⟨a,b,_,ho,hc⟩ := h
  have hs : s = Ioo a b ∪ (s ∩ {a,b}) := by
    ext x
    refine ⟨fun hx => ?_, fun hx => hx.elim (fun h => ho h) (fun h => h.1)⟩
    have hx' := hc hx
    rcases hx'.1.eq_or_lt with rfl | hl
    · exact Or.inr ⟨hx, Or.inl rfl⟩
    rcases hx'.2.eq_or_lt with rfl | hr
    · exact Or.inr ⟨hx, Or.inr rfl⟩
    exact Or.inl ⟨hl,hr⟩
  rw [hs]
  exact measurableSet_Ioo.union ((Set.finite_singleton b).insert a |>.subset
    (inter_subset_right (s := s))).measurableSet

variable {c : ℝ} {p : ℕ}

theorem Piece.error (hs : Piece s) (hc : 0 < c) (hp : 0 < p) :
    |∫ x in s, h c (p*x)| ≤ osc c / p := by
  obtain ⟨a,b,hab,ho,hc'⟩ := hs
  have he : s =ᵐ[volume] Ioc a b := by
    apply EventuallyEq.trans _ Ioc_ae_eq_Icc.symm
    filter_upwards [Ioo_ae_eq_Icc (μ := volume) (a:=a) (b:=b)] with x hx
    exact propext ⟨fun h => hc' h, fun h => ho (hx.symm ▸ h : x ∈ Ioo a b)⟩
  rw [setIntegral_congr_set he, ← intervalIntegral.integral_of_le hab]
  exact periodic_discrepancy hc hp a b

theorem periodic_int (hc : 0 < c) (p : ℕ) (hu : U ⊆ Icc 0 1) :
    IntegrableOn (fun x : ℝ => h c (p*x)) U := by
  apply IntegrableOn.of_bound (finite_unit hu).lt_top _ 1
  · filter_upwards with x
    simpa using abs_h hc (p*x)
  · exact (((measurable_g c).comp (measurable_const.mul measurable_id)).sub
      measurable_const).aestronglyMeasurable

theorem Few.error (hf : Few U m) (hu : U ⊆ Icc 0 1) (hc : 0 < c) (hp : 0 < p) :
    |∫ x in U, h c (p*x)| ≤ m * (osc c / p) := by
  obtain ⟨S,⟨hs,hp',rfl⟩,hcard⟩ := hf
  rw [sUnion_eq_biUnion]
  change |∫ x in ⋃ s ∈ S, id s, h c (p*x)| ≤ _
  rw [integral_biUnion_finset S (s := id) (fun s h => (hs s h).meas) hp'
    (fun _ h => periodic_int hc p ((subset_sUnion_of_mem h).trans hu))]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun s h => (hs s h).error hc hp)).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (div_nonneg (osc_nonneg _) (by positivity))

theorem g_int (hc : 0 < c) (p : ℕ) (hu : U ⊆ Icc 0 1) :
    IntegrableOn (fun x : ℝ => g c (p*x)) U := by
  apply IntegrableOn.of_bound (finite_unit hu).lt_top
    ((measurable_g c).comp (measurable_const.mul measurable_id)).aestronglyMeasurable (2*c+1)
  filter_upwards with x
  change ‖g c (p*x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (g_nonneg c _)]
  exact g_bound hc _

theorem discrepancy (hc : 0 < c) (hp : 0 < p) (hu : U ⊆ Icc 0 1)
    (hm : MeasurableSet U) (hf : Few U m) :
    |(∫ x in U, actual c p x) - 2*c * volume.real U| ≤ (edge c + m * osc c)/p := by
  have hi := g_int hc p hu
  have he : (∫ x in U, actual c p x) - 2*c * volume.real U =
      (∫ x in U, actual c p x - g c (p*x)) + (∫ x in U, h c (p*x)) := by
    unfold h
    rw [integral_sub (actual_int hc hu p) hi, integral_sub hi
      (integrableOn_const (finite_unit hu)), setIntegral_const, smul_eq_mul]
    ring
  rw [he, add_div, mul_div_assoc]
  exact (abs_add_le ..).trans (add_le_add (strip_error hc hp hu hm) (hf.error hu hc hp))

def drift (c : ℝ) (U : Set ℝ) (p : ℕ) : ℝ :=
  -((∫ x in U, actual c p x) - 2*c * volume.real U)/p

theorem drift_bound (hc : 0 < c) (hp : 0 < p) (hu : U ⊆ Icc 0 1)
    (hm : MeasurableSet U) (hf : Few U m) :
    |drift c U p| ≤ (edge c + m * osc c)/p^2 := by
  rw [drift, abs_div, abs_neg, abs_of_nonneg (Nat.cast_nonneg p : (0:ℝ) ≤ p), sq, ← div_div]
  exact div_le_div_of_nonneg_right (discrepancy hc hp hu hm hf) (by positivity)

end PrimeGrid.General
end
