module
public import PrimeGrid.General.Geometry

/-!
# Survivor frontier and conditioning on one source digit
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

variable {ι : Type*} {c x : ℝ} {p a : ℕ}
open scoped Classical

theorem mem_cell_interior (hp : 0 < p) :
    x ∈ interior (cell c p a) ↔ |p*x - a| < c ∧ x ∈ Ioo (0:ℝ) 1 := by
  have hp' : (0:ℝ) < p := by positivity
  rw [cell, interior_inter, interior_Icc, interior_Icc, mem_inter_iff,
    mem_Ioo, div_lt_iff₀ hp', lt_div_iff₀ hp', abs_lt]
  apply and_congr_left'
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem exposed_iff {S : Finset ι} {d a : ι → ℕ} (hd : ∀ i ∈ S, 0 < d i) :
    Exposed c S d a x ↔ x ∈ Ioo (0:ℝ) 1 ∧
      ∀ i ∈ S, x ∉ interior (cell c (d i) (a i)) := by
  apply and_congr_right
  intro hx
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [mem_cell_interior (hd i hi), and_iff_left hx, not_lt]

/-- An interior frontier point of the actual survivor is a deleted, exposed endpoint. -/
theorem survivor_frontier {S : Finset ι} {d a : ι → ℕ} (hd : ∀ i ∈ S, 0 < d i)
    (hx : x ∈ Ioo (0:ℝ) 1) (hf : x ∈ frontier (Icc 0 1 \ deleted c S d a)) :
    x ∈ deleted c S d a ∧ (x ∈ ends c c S d a ∪ ends c (-c) S d a) := by
  rw [sdiff_eq] at hf
  have he := frontier_inter_subset _ _ hf
  rw [frontier_compl, frontier_Icc zero_le_one] at he
  have hn : x ∉ ({0,1} : Set ℝ) := by simp [hx.1.ne',hx.2.ne]
  have h := (he.resolve_left fun h => hn h.1).2
  rw [frontier, (deleted_closed ..).closure_eq] at h
  exact ⟨h.1,exposed_boundary hd hx h.1 h.2⟩

variable {n : ℕ} {d : Fin n → ℕ}
open Function ProbabilityTheory

def fixedDigit (d : Fin n → ℕ) (i : Fin n) (a : Fin (d i)) : Set (Sample d) :=
  {w | w i = a}

theorem fixed_inter (hd : ∀ i, 2 ≤ d i) (i : Fin n) (a : Fin (d i))
    (A : Set (Sample d)) :
    (law d).real (fixedDigit d i a ∩ A) =
      (𝔼 w : Sample d, A.indicator (1 : Sample d → ℝ) (update w i a)) / d i := by
  have := sample_nonempty hd
  have : NeZero (d i) := ⟨by have := hd i; omega⟩
  let f := (fixedDigit d i a ∩ A).indicator (1 : Sample d → ℝ)
  have he (w : Sample d) (b : Fin (d i)) :
      f (update w i b) = if b = a then A.indicator (1 : Sample d → ℝ) (update w i b) else 0 := by
    by_cases h : b = a <;> simp [f, indicator, fixedDigit, h]
  have hm : MeasurableSet (fixedDigit d i a ∩ A) := (Set.to_countable _).measurableSet
  rw [← integral_indicator_one hm, integral_law, ← resample i f]
  have hu (w : Sample d) : avg i f w =
      A.indicator (1 : Sample d → ℝ) (update w i a) / d i := by
    simp_rw [avg, Fintype.expect_eq_sum_div_card, he, Fintype.sum_ite_eq', Fintype.card_fin]
  simp only [hu, Finset.expect_div]

theorem fixed_mass (hd : ∀ i, 2 ≤ d i) (i : Fin n) (a : Fin (d i)) :
    (law d).real (fixedDigit d i a) = 1 / (d i : ℝ) := by
  have := sample_nonempty hd
  simpa using fixed_inter hd i a univ

theorem fixed_conditional (hd : ∀ i, 2 ≤ d i) (i : Fin n) (a : Fin (d i))
    (A : Set (Sample d)) :
    (cond (law d) (fixedDigit d i a)).real A =
      𝔼 w : Sample d, A.indicator (1 : Sample d → ℝ) (update w i a) := by
  have hm : MeasurableSet (fixedDigit d i a) := (Set.to_countable _).measurableSet
  have hp : 0 < (d i : ℝ) := Nat.cast_pos.mpr (by have := hd i; omega)
  rw [Measure.real_def, cond_apply hm, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← Measure.real_def, ← Measure.real_def, fixed_mass hd, fixed_inter hd]
  field_simp

theorem exposure_probability {q r : ℕ} {S : Finset (Fin n)}
    (hb : 0 < beta c) (hq : 2 ≤ q) (hk : 2*(k c : ℝ) ≤ q)
    (hv : Comparison (k c) q) (hd : ∀ i, 2 ≤ d i) (hm : Function.Injective d)
    (he : S.image d = primes q r) {i : Fin n} (hi : i ∈ S) (a : Fin (d i)) (t : ℝ) :
    (cond (law d) (fixedDigit d i a)).real
      {w | Exposed c S d (values w) (point t (d i) a)} ≤
      4 * V (k c) q r * price c q (point t (d i) a) := by
  rw [fixed_conditional hd]
  apply le_trans _ (exposed_conditional hb hq hk hv hd hm he hi a t)
  apply Finset.expect_le_expect
  intro w _
  simp [exposedFlag, Set.indicator]

theorem prime_frontier (c : ℝ) (q r : ℕ) (w : Ω) (hx : x ∈ Ioo (0:ℝ) 1)
    (hf : x ∈ frontier (UP c q r w)) :
    x ∉ UP c q r w ∧ ∃ p ∈ primes q r,
      (x = point c p (numerator w p) ∨ x = point (-c) p (numerator w p)) ∧
      ∀ i ∈ primes q r, x ∉ interior (cell c i (numerator w i)) := by
  have hd : ∀ p ∈ primes q r, 0 < id p := fun _ h => (mem_primes.mp h).2.2.pos
  obtain ⟨hdx,hend⟩ := survivor_frontier (a:=numerator w) hd hx hf
  refine ⟨fun h => h.2 hdx, ?_⟩
  rcases Finset.mem_union.mp hend with hh|hh <;>
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hh <;>
    obtain ⟨hp,hex⟩ := Finset.mem_filter.mp hp
  · exact ⟨p,hp,Or.inl rfl,((exposed_iff hd).mp hex).2⟩
  · exact ⟨p,hp,Or.inr rfl,((exposed_iff hd).mp hex).2⟩

end PrimeGrid.General
end
