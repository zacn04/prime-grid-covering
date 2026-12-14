module
public import PrimeGrid.General.Pieces
public import Mathlib.Data.Set.Card

/-!
# Identification with the actual topological components
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

def family (U : Set ℝ) : Set (Set ℝ) := connectedComponentIn U '' U

variable {U s : Set ℝ} {m : ℕ}

theorem Piece.preconnected (h : Piece s) : IsPreconnected s := by
  obtain ⟨a,b,_,ho,hc⟩ := h
  apply isPreconnected_iff_ordConnected.mpr
  apply Set.ordConnected_iff.mpr
  rintro x hx y hy _ z ⟨hz,hz'⟩
  rcases hz.eq_or_lt with rfl|hl
  · exact hx
  rcases hz'.eq_or_lt with rfl|hr
  · exact hy
  exact ho ⟨lt_of_le_of_lt (hc hx).1 hl, lt_of_lt_of_le hr (hc hy).2⟩

theorem piece_of_connected (h : IsConnected s) (hu : s ⊆ Icc 0 1) : Piece s := by
  have hb := bddBelow_Icc.mono hu
  have ht := bddAbove_Icc.mono hu
  refine ⟨sInf s,sSup s,(csInf_le hb h.1.choose_spec).trans (le_csSup ht h.1.choose_spec),?_,
    fun _ hx => ⟨csInf_le hb hx,le_csSup ht hx⟩⟩
  intro x hx
  obtain ⟨a,ha,hl⟩ := exists_lt_of_csInf_lt h.1 hx.1
  obtain ⟨b,hb,hr⟩ := exists_lt_of_lt_csSup h.1 hx.2
  exact Set.ordConnected_iff.mp h.2.ordConnected a ha b hb (hl.trans hr).le ⟨hl.le,hr.le⟩

theorem families_le (h : Few U m) : (family U).Finite ∧ (family U).ncard ≤ m := by
  classical
  obtain ⟨S,⟨hs,_,he⟩,hc⟩ := h
  let f : Set ℝ → Set ℝ := fun s =>
    connectedComponentIn U (if h : s.Nonempty then h.choose else 0)
  have hl : family U ⊆ f '' (S : Set (Set ℝ)) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨s,hs',hx'⟩ := mem_sUnion.mp (he.symm ▸ hx : x ∈ ⋃₀ (S : Set (Set ℝ)))
    have hu : s ⊆ U := he ▸ subset_sUnion_of_mem hs'
    have hn : s.Nonempty := ⟨x,hx'⟩
    refine ⟨s,hs',?_⟩
    rw [show f s = connectedComponentIn U hn.choose by simp [f,hn]]
    exact connectedComponentIn_eq ((hs _ hs').preconnected.subset_connectedComponentIn
      hn.choose_spec hu hx')
  have hf := S.finite_toSet.image f
  refine ⟨hf.subset hl, (ncard_le_ncard hl hf).trans ((ncard_image_le S.finite_toSet).trans ?_)⟩
  rwa [ncard_coe_finset]

theorem family_union (U : Set ℝ) : ⋃₀ family U = U := by
  ext x
  rw [mem_sUnion]
  refine ⟨?_,fun hx => ⟨_,⟨x,hx,rfl⟩,mem_connectedComponentIn hx⟩⟩
  rintro ⟨_,⟨y,hy,rfl⟩,hx⟩
  exact connectedComponentIn_subset _ _ hx

theorem family_pieces (h : (family U).Finite) (hu : U ⊆ Icc 0 1) :
    Pieces U h.toFinset := by
  unfold Pieces
  simp only [h.mem_toFinset, h.coe_toFinset, family_union, and_true]
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact piece_of_connected (isConnected_connectedComponentIn_iff.mpr hx)
      ((connectedComponentIn_subset ..).trans hu)
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro z hz hw
    exact hne ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hw).symm)

/-- The minimum used in the drift calculation is exactly the number of distinct
nonempty topological connected components. -/
theorem components_eq (hu : U ⊆ Icc 0 1) (h : Few U m) :
    components U = (family U).ncard := by
  obtain ⟨hf,hl⟩ := families_le h.attained
  apply le_antisymm _ hl
  apply Few.minimal
  exact ⟨hf.toFinset, family_pieces hf hu, (ncard_eq_toFinset_card _ hf).symm.le⟩

theorem component_discrepancy {c : ℝ} (hc : 0 < c) {p : ℕ} (hp : 0 < p)
    (hu : U ⊆ Icc 0 1) (hm : MeasurableSet U) (hf : (family U).Finite) :
    |(∫ x in U, actual c p x) - 2*c * volume.real U| ≤
      (edge c + (family U).ncard * osc c)/p :=
  discrepancy hc hp hu hm ⟨hf.toFinset, family_pieces hf hu, (ncard_eq_toFinset_card _ hf).symm.le⟩

end PrimeGrid.General
end
