import PrimeGrid

/-!
Regression examples at small, integer-multiplicity and nonintegral larger radii.
The last two examples check that the predictable drift can change sign with the history.
-/

open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General.Tests

example : k (1/4) = 0 ∧ beta (1/4) = 1/2 := by
  rw [(small_radius (by norm_num : (0:ℝ) < 1/4) (by norm_num)).1,
    (small_radius (by norm_num : (0:ℝ) < 1/4) (by norm_num)).2]
  norm_num

example : beta 1 = 0 ∧ g 1 0 = 3 ∧ g 1 (1/2) = 2 := by
  norm_num [beta_one, g, lattice, Int.card_Icc]

example : (openLattice 1 0).card = 1 := by
  norm_num [openLattice, Int.card_Ioo]

example : g (3/4) 0 = 1 ∧ g (3/4) (1/2) = 2 := by
  norm_num [g, lattice, Int.card_Icc]

example : (3/4 : ℝ) ∈ cell 1 4 2 ∧ (3/4 : ℝ) ∈ cell 1 4 3 := by
  norm_num [cell]

-- The label at the right endpoint of the later cell is hidden by the earlier one.
example : ¬Exposed (3/4) ({3,5} : Finset ℕ) id (fun _ => 1) (point (3/4) 5 1) := by
  intro h
  have hh := h.2 3 (by simp)
  norm_num [point] at hh

example (w : Ω) : realF (5/4) 3 (7/2) w = 1 ∧ realV (5/4) 3 (7/2) = 1 := by
  rw [floor_F _ (by norm_num) (by norm_num), floor_V _ (by norm_num) (by norm_num)]
  exact ⟨FP_empty _ (by norm_num) w, V_empty _ (by norm_num)⟩

private def low : Ω := fun p => ⟨0,p.property.pos⟩

private def high : Ω := fun p =>
  if h : p.val = 7 then ⟨6,by omega⟩ else ⟨0,p.property.pos⟩

private theorem primes_test : primes 3 10 = {5,7} := by
  ext p
  rw [mem_primes, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hl,hu,hp⟩
    interval_cases p <;> first | omega | exact absurd hp (by decide)
  · rintro (rfl|rfl) <;> decide

private theorem survivor_high : UP (5/4) 3 10 high = Ioo (1/4) (19/28) := by
  have h5 : numerator high 5 = 0 := by rw [numerator, dite_eq_left (by decide)]; rfl
  have h7 : numerator high 7 = 6 := by rw [numerator, dite_eq_left (by decide)]; rfl
  ext x
  simp [UP, primes_test, cell, h5, h7]
  norm_num
  grind

private theorem survivor_low : UP (5/4) 3 10 low = Ioc (1/4) 1 := by
  have h5 : numerator low 5 = 0 := by rw [numerator, dite_eq_left (by decide)]; rfl
  have h7 : numerator low 7 = 0 := by rw [numerator, dite_eq_left (by decide)]; rfl
  ext x
  simp [UP, primes_test, cell, h5, h7]
  norm_num
  grind

private theorem replace_endpoints {U T : Set ℝ} (he : U =ᵐ[volume] T) (c : ℝ) (p : ℕ) :
    drift c U p = drift c T p := by
  rw [drift, drift, setIntegral_congr_set he, measureReal_congr he]

set_option maxHeartbeats 1000000 in
example : deltaP (5/4) 3 11 high = -1/847 := by
  rw [deltaP, show 11-1=10 by rfl, survivor_high, replace_endpoints Ioo_ae_eq_Icc, drift,
    ← sum_hit _ (by decide) (Icc_subset_Icc (by norm_num) (by norm_num)) measurableSet_Icc]
  norm_num [Fin.sum_univ_succ, hit, cell, Icc_inter_Icc, Real.volume_real_Icc]

set_option maxHeartbeats 1000000 in
example : deltaP (5/4) 3 11 low = 1/88 := by
  rw [deltaP, show 11-1=10 by rfl, survivor_low, replace_endpoints Ioc_ae_eq_Icc, drift,
    ← sum_hit _ (by decide) (Icc_subset_Icc (by norm_num) (by norm_num)) measurableSet_Icc]
  norm_num [Fin.sum_univ_succ, hit, cell, Icc_inter_Icc, Real.volume_real_Icc]

end PrimeGrid.General.Tests
end
