import PrimeGrid

/-!
Independent boundary checks for the definitions in the root module.
The single denominator 2 has a clipped cell of mass 1/4 and a full cell
of mass 1/2. The products and both sums use the post-deletion factor.
-/

open MeasureTheory PrimeGrid Set
noncomputable section
namespace BoundaryChecks

private def two : Fin 1 → ℕ := fun _ => 2
private def zeroDigit : Sample two := fun _ => (0 : Fin 2)
private def oneDigit : Sample two := fun _ => (1 : Fin 2)

example : F two 1 zeroDigit = 3 / 4 := by
  have h := F_step two 0 zeroDigit
  norm_num [U, hit, zeroDigit, two, cell, Icc_inter_Icc, Real.volume_real_Icc] at h
  exact h

example : F two 1 oneDigit = 1 / 2 := by
  have h := F_step two 0 oneDigit
  norm_num [U, hit, oneDigit, two, cell, Icc_inter_Icc, Real.volume_real_Icc] at h
  exact h

example : V two 1 = 1 / 2 ∧ b two 1 = 1 / 4 ∧ A two 1 = 1 := by
  norm_num [V, b, A, two, factor, Fin.sum_univ_one, Fin.prod_univ_one]

example : (∫ w, F two 1 w ∂law two) = 5 / 8 := by
  rw [integral_F (fun i => le_refl (two i)) (by intro i j hij; omega)]
  norm_num [V, b, two, factor, Fin.sum_univ_one, Fin.prod_univ_one]

-- The shared endpoint really belongs to both closed cells.
example : (1 / 4 : ℝ) ∈ cell 2 0 ∩ cell 2 1 := by
  norm_num [cell]

-- The lower prime is excluded, the upper prime included.
example : primes 2 3 = {3} := by
  ext p
  rw [mem_primes, Finset.mem_singleton]
  exact ⟨fun h => by omega, fun h => by subst p; decide⟩

example : realPrimes (5 / 2) 3 = {3} := by
  ext p
  rw [mem_realPrimes, Finset.mem_singleton]
  constructor
  · rintro ⟨h₁, h₂, _⟩
    have h₃ : 2 < p := by exact_mod_cast (show (2 : ℝ) < p by linarith)
    have h₄ : p ≤ 3 := by exact_mod_cast h₂
    omega
  · rintro rfl
    norm_num [Nat.prime_three]

-- The lower prime is excluded, and the next integer is beyond the window.
example (w : Ω) : realF 3 (7 / 2) w = 1 ∧ realV 3 (7 / 2) = 1 := by
  rw [floor_F (by norm_num) (by norm_num), floor_V (by norm_num) (by norm_num)]
  exact ⟨FP_empty (by norm_num) w, VP_empty (by norm_num)⟩

end BoundaryChecks
end

