module
public import PrimeGrid.General.Pieces

/-!
# Exposed labels and the number of surviving intervals
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General



private theorem gap_piece {D : Set ℝ} (hd : IsClosed D) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ y ∈ Ioo a b, y ∈ D → y ∈ interior D) :
    Few (Icc a b \ D) 1 := by
  by_cases hu : (Icc a b \ D).Nonempty
  · obtain ⟨x,⟨hxa,hxb⟩,hx⟩ := hu
    refine Piece.one ⟨a,b,hab,?_,sdiff_subset⟩
    intro y hy
    refine ⟨Ioo_subset_Icc_self hy, fun hdy => ?_⟩
    have hsub : uIcc x y ⊆ Dᶜ ∪ interior D := by
      intro z hz
      by_cases hzd : z ∈ D
      · have hne : z ≠ x := by rintro rfl; exact hx hzd
        right
        apply h z _ hzd
        obtain ⟨hay,hyb⟩ := hy
        rcases mem_uIcc.mp hz with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> constructor <;> grind
      · exact Or.inl hzd
    obtain ⟨z,_,hz,hz'⟩ := isPreconnected_uIcc Dᶜ (interior D) hd.isOpen_compl isOpen_interior
      hsub ⟨x,left_mem_uIcc,hx⟩ ⟨y,right_mem_uIcc,h _ hy hdy⟩
    exact hz (interior_subset hz')
  · rw [not_nonempty_iff_eq_empty.mp hu]
    exact few_empty _

/-- Cut at deleted points containing the entire relative interior frontier. -/
theorem partition_bound {D : Set ℝ} (hd : IsClosed D) {a b : ℝ} (hab : a ≤ b)
    (B : Finset ℝ) (hb : ∀ x ∈ B, x ∈ Ioo a b ∧ x ∈ D)
    (hcut : ∀ y ∈ Ioo a b, y ∈ D → y ∉ interior D → y ∈ B) :
    Few (Icc a b \ D) (B.card + 1) := by
  induction B using Finset.induction_on_min generalizing a with
  | empty =>
    exact gap_piece hd hab fun y hy hd' => by
      by_contra hn
      exact Finset.notMem_empty _ (hcut _ hy hd' hn)
  | insert x S hmin ih =>
    obtain ⟨⟨hax,hxb⟩,hx⟩ := hb x (Finset.mem_insert_self ..)
    have hl := gap_piece hd hax.le (by
      intro y hy hyd
      by_contra hyn
      rcases Finset.mem_insert.mp (hcut y ⟨hy.1,hy.2.trans hxb⟩ hyd hyn) with rfl|hys
      · exact lt_irrefl _ hy.2
      · exact (hmin y hys).not_ge hy.2.le)
    have hr := ih hxb.le (fun y hy => by
      obtain ⟨⟨_,hyb⟩,hyd⟩ := hb _ (Finset.mem_insert_of_mem hy)
      exact ⟨⟨hmin y hy,hyb⟩,hyd⟩) (fun y hy hyd hn =>
        (Finset.mem_insert.mp (hcut y ⟨hax.trans hy.1,hy.2⟩ hyd hn)).resolve_left hy.1.ne')
    have hdis : Disjoint (Icc a x \ D) (Icc x b \ D) := by
      apply Set.disjoint_left.mpr
      rintro z ⟨⟨_,hz⟩,hn⟩ ⟨⟨hz',_⟩,_⟩
      exact hn ((le_antisymm hz hz').symm ▸ hx)
    have he : Icc a b \ D = (Icc a x \ D) ∪ (Icc x b \ D) := by
      rw [← union_sdiff_distrib, Icc_union_Icc_eq_Icc hax.le hxb.le]
    have hnot : x ∉ S := fun hx => (hmin x hx).false
    rw [he, Finset.card_insert_of_notMem hnot, add_comm (S.card + 1)]
    exact hl.union hr hdis

variable {ι : Type*} {c : ℝ} {S : Finset ι} {d a : ι → ℕ}

def deleted (c : ℝ) (S : Finset ι) (d a : ι → ℕ) :=
  ⋃ i ∈ S, cell c (d i) (a i)

def point (t : ℝ) (q a : ℕ) : ℝ := (a + t) / q

/-- At a labelled endpoint the source digit itself satisfies equality. Testing
*every* processed digit for absence of strict coverage therefore includes it harmlessly. -/
def Exposed (c : ℝ) (S : Finset ι) (d a : ι → ℕ) (x : ℝ) :=
  x ∈ Ioo (0:ℝ) 1 ∧ ∀ i ∈ S, c ≤ |d i * x - a i|

open scoped Classical
def marks (c t : ℝ) (S : Finset ι) (d a : ι → ℕ) :=
  S.filter fun i => Exposed c S d a (point t (d i) (a i))

def ends (c t : ℝ) (S : Finset ι) (d a : ι → ℕ) :=
  (marks c t S d a).image fun i => point t (d i) (a i)

theorem deleted_closed (c : ℝ) (S : Finset ι) (d a : ι → ℕ) :
    IsClosed (deleted c S d a) :=
  S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc.inter isClosed_Icc

theorem endpoint_abs {t : ℝ} (hc : 0 < c) (ht : t = c ∨ t = -c)
    {q : ℕ} (hq : 0 < q) (a : ℕ) : |q * point t q a - a| = c := by
  rw [point, mul_div_cancel₀ _ (by positivity : (q:ℝ) ≠ 0), add_sub_cancel_left]
  rcases ht with rfl|rfl <;> simp [abs_of_pos hc]

theorem ends_deleted (hc : 0 < c) {t : ℝ} (ht : t = c ∨ t = -c)
    (hd : ∀ i ∈ S, 0 < d i) {x : ℝ} (hx : x ∈ ends c t S d a) :
    x ∈ Ioo (0:ℝ) 1 ∧ x ∈ deleted c S d a := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  exact ⟨he.1, mem_iUnion₂.mpr ⟨i,hi,(mem_cell (hd i hi)).mpr
    ⟨(endpoint_abs hc ht (hd i hi) _).le,Ioo_subset_Icc_self he.1⟩⟩⟩

theorem interior_hit (hd : ∀ i ∈ S, 0 < d i) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    {i : ι} (hi : i ∈ S) (hh : |d i * x - a i| < c) :
    x ∈ interior (deleted c S d a) := by
  let T := {y : ℝ | |d i * y - a i| < c} ∩ Ioo (0:ℝ) 1
  have ho : IsOpen T := (isOpen_lt (by fun_prop) continuous_const).inter isOpen_Ioo
  refine interior_maximal ?_ ho (show x ∈ T from ⟨hh,hx⟩)
  exact fun y hy => mem_iUnion₂.mpr ⟨i,hi,(mem_cell (hd i hi)).mpr
    ⟨le_of_lt hy.1,Ioo_subset_Icc_self hy.2⟩⟩

theorem exposed_boundary (hd : ∀ i ∈ S, 0 < d i) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (hy : x ∈ deleted c S d a) (hn : x ∉ interior (deleted c S d a)) :
    x ∈ ends c c S d a ∪ ends c (-c) S d a := by
  have he : Exposed c S d a x :=
    ⟨hx, fun i hi => le_of_not_gt fun h => hn (interior_hit hd hx hi h)⟩
  obtain ⟨i,hi,hh⟩ := mem_iUnion₂.mp hy
  have hp : 0 < (d i : ℝ) := Nat.cast_pos.mpr (hd i hi)
  have hab := le_antisymm ((mem_cell (hd i hi)).mp hh).1 (he.2 i hi)
  have hm (t : ℝ) (ht : point t (d i) (a i) = x) : x ∈ ends c t S d a :=
    Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,ht.symm ▸ he⟩,ht⟩
  rw [Finset.mem_union]
  rcases le_total 0 ((d i:ℝ)*x - a i) with h|h
  · rw [abs_of_nonneg h] at hab
    left
    exact hm _ ((div_eq_iff hp.ne').mpr (by linarith))
  · rw [abs_of_nonpos h] at hab
    right
    exact hm _ ((div_eq_iff hp.ne').mpr (by linarith))

theorem few_marks (hc : 0 < c) (hd : ∀ i ∈ S, 0 < d i) (a : ι → ℕ) :
    Few (Icc 0 1 \ deleted c S d a)
      ((marks c c S d a).card + (marks c (-c) S d a).card + 1) := by
  have h := partition_bound (deleted_closed c S d a) zero_le_one
    (ends c c S d a ∪ ends c (-c) S d a)
    (fun _ hx => (Finset.mem_union.mp hx).elim
      (ends_deleted hc (Or.inl rfl) hd) (ends_deleted hc (Or.inr rfl) hd))
    (fun _ hx => exposed_boundary hd hx)
  obtain ⟨T,hT,ht⟩ := h
  exact ⟨T,hT,ht.trans (Nat.add_le_add
    ((Finset.card_union_le ..).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) le_rfl)⟩

theorem component_bound (hc : 0 < c) (hd : ∀ i ∈ S, 0 < d i) (a : ι → ℕ) :
    components (Icc 0 1 \ deleted c S d a) ≤
      (marks c c S d a).card + (marks c (-c) S d a).card + 1 :=
  (few_marks hc hd a).minimal

theorem component_crude (hc : 0 < c) (hd : ∀ i ∈ S, 0 < d i) (a : ι → ℕ) :
    components (Icc 0 1 \ deleted c S d a) ≤ S.card + S.card + 1 :=
  (component_bound hc hd a).trans
    (Nat.add_le_add (Nat.add_le_add (Finset.card_filter_le ..) (Finset.card_filter_le ..)) le_rfl)

end PrimeGrid.General
end
