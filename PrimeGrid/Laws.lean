module
public import PrimeGrid.Maximal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic

/-!
# Finite probability statements in mathlib notation

The product law, marginal distributions, independence, L² membership and
conditional expectations are explicit here. The last statements expand the
product maximum and check the zero-length case.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Function
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid

variable {n : ℕ} {d : Fin n → ℕ}

theorem finite_probability (hd : ∀ i, 2 ≤ d i) : IsProbabilityMeasure (law d) := by
  have := sample_nonempty hd
  infer_instance

theorem finite_uniform (hd : ∀ i, 2 ≤ d i) (i : Fin n) :
    (law d).map (fun w => w i) = digit (d i) := by
  have : ∀ j, NeZero (d j) := fun j => ⟨by have := hd j; omega⟩
  rw [law_eq_pi]
  exact (measurePreserving_eval (fun j => digit (d j)) i).map_eq

theorem finite_independence (hd : ∀ i, 2 ≤ d i) :
    iIndepFun (fun i => fun w : Sample d => w i) (law d) := by
  have : ∀ j, NeZero (d j) := fun j => ⟨by have := hd j; omega⟩
  rw [law_eq_pi]
  exact iIndepFun_pi (X := fun _ a => a) (fun _ => measurable_id.aemeasurable)

theorem initial (d : Fin n → ℕ) (w : Sample d) :
    F d 0 w = 1 ∧ V d 0 = 1 ∧ b d 0 = 0 ∧ A d 0 = 0 := by simp [V, b, A]

theorem F_integrable (hd : ∀ i, 2 ≤ d i) (j : ℕ) : Integrable (F d j) (law d) := by
  have := finite_probability hd
  exact Integrable.of_finite

theorem X_integrable (hd : ∀ i, 2 ≤ d i) (j : ℕ) : Integrable (X d j) (law d) :=
  (F_integrable hd j).div_const _

theorem M_memLp (hd : ∀ i, 2 ≤ d i) (j : ℕ) : MemLp (M d j) 2 (law d) := by
  have := sample_nonempty hd
  exact (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).2
    (M_square_integrable j)

theorem history_frozen (d : Fin n → ℕ) {j : ℕ} (hj : n ≤ j) :
    filtration d j = ⊤ := by
  refine top_unique fun s _ w v h => ?_
  rw [show w = v from funext (fun i => h i (i.isLt.trans_le hj))]

theorem known_avg (i : Fin n) {f : Sample d → ℝ} (hf : Known (i.val + 1) f) :
    Known i.val (avg i f) := by
  intro w v h
  refine Finset.expect_congr rfl fun a _ => hf ?_
  intro k hk
  by_cases he : k = i
  · subst k
    simp
  · rw [update_of_ne he, update_of_ne he]
    exact h k (by omega)

/-- Resampling only digit i is a version of conditional expectation given the first i
digits for any function of the first i + 1 digits. -/
theorem condExp_eq_avg (hd : ∀ i, 2 ≤ d i) (i : Fin n) {f : Sample d → ℝ}
    (hf : Known (i.val + 1) f) :
    (law d)[f | filtration d i] =ᵐ[law d] avg i f := by
  have := sample_nonempty hd
  have : NeZero (d i) := ⟨by have := hd i; omega⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((filtration d).le i) Integrable.of_finite
    (fun _ _ _ => Integrable.of_finite.integrableOn) ?_
    (known_avg i hf).meas.stronglyMeasurable.aestronglyMeasurable
  intro s h _
  have h' := (filtration d).le i s h
  have hk : Known i.val (s.indicator (fun _ => (1 : ℝ))) := by
    intro w v hw
    have he : w ∈ s ↔ v ∈ s := h hw
    by_cases hw' : w ∈ s <;> simp [hw', ← he]
  rw [← integral_indicator h', ← integral_indicator h', integral_law, integral_law]
  simpa only [← Set.indicator_mul_left, one_mul] using (test_avg i hk f).symm

theorem condExp_F (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (i : Fin n) :
    (law d)[F d (i.val + 1) | filtration d i] =ᵐ[law d]
      fun w => factor (d i) * F d i w + 1 / (2 * (d i : ℝ) ^ 2) :=
  (condExp_eq_avg hd i (F_known d _)).trans (ae_of_all _ (conditional_F hd hs i))

theorem condExp_centered_sq (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (i : Fin n) :
    (law d)[fun w => (F d (i.val + 1) w - avg i (F d (i.val + 1)) w) ^ 2 | filtration d i]
      ≤ᵐ[law d] fun w => F d i w / (d i : ℝ) ^ 2 := by
  have hk := known_avg i (F_known d (i.val + 1))
  have hf : Known (i.val + 1) (fun w => (F d (i.val + 1) w - avg i (F d (i.val + 1)) w) ^ 2) := by
    intro w v hw
    simp only [F_known d _ hw, hk (hw.mono (Nat.le_succ _))]
  filter_upwards [condExp_eq_avg hd i hf] with w hw
  rw [hw, avg]
  simp only [show ∀ a, avg i (F d (i.val + 1)) (update w i a) =
      avg i (F d (i.val + 1)) w from fun a => hk (update_agree i w a)]
  exact conditional_variance hd hs i w

theorem condExp_variance (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) (i : Fin n) :
    (law d)[fun w => (F d (i.val + 1) w -
      (law d)[F d (i.val + 1) | filtration d i] w) ^ 2 | filtration d i]
      ≤ᵐ[law d] fun w => F d i w / (d i : ℝ) ^ 2 := by
  refine Filter.EventuallyLE.trans (condExp_congr_ae ?_).le (condExp_centered_sq hd hs i)
  filter_upwards [condExp_eq_avg hd i (F_known d (i.val + 1))] with w hw
  simp only [hw]

/-- Direct statement with the product distribution and the maximum expanded. -/
theorem finite_maximal_pi (hd : ∀ i, 2 ≤ d i) (hs : StrictMono d) :
    (∫ w : Sample d, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun j => |volume.real (U d j w) / V d j - 1| ^ 2)
      ∂Measure.pi (fun i => uniformOn (univ : Set (Fin (d i))))) ≤
      8 * (1 + b d n) * A d n + 2 * b d n ^ 2 := by
  have h := finite_maximal hd hs
  rw [law_eq_pi] at h
  exact h

theorem empty_horizon (d : Fin 0 → ℕ) :
    (∫ w, maxErr d w ∂law d) = 0 ∧ 8 * (1 + b d 0) * A d 0 + 2 * b d 0 ^ 2 = 0 := by
  simp [maxErr, err, V, A, b]

end PrimeGrid
end
