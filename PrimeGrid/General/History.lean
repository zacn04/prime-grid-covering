module
public import PrimeGrid.General.PrimeModel

/-!
# The prime-indexed filtration and the infinite-space martingale
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

variable {c : ℝ} {q r t j : ℕ}

def Same (q r : ℕ) (w z : Ω) : Prop :=
  ∀ p ∈ primes q r, numerator w p = numerator z p

@[instance_reducible] def seen (q r : ℕ) : MeasurableSpace Ω where
  MeasurableSet' s := ∀ ⦃w z⦄, Same q r w z → (w ∈ s ↔ z ∈ s)
  measurableSet_empty := fun _ _ _ => Iff.rfl
  measurableSet_compl _ h := fun _ _ hw => not_congr (h hw)
  measurableSet_iUnion _ h := fun _ _ hw => by
    simp only [mem_iUnion]
    exact exists_congr fun i => h i hw

theorem num_project (i : Fin (len q t)) (w : Ω) :
    numerator w (enum q t i) = (project q t w i).val := by
  rw [numerator, dite_eq_left (mem_primes.mp (enum_mem i)).2.2]
  rfl

theorem same_iff (h : (past (len q t) j).image (enum q t) = primes q r)
    {w z : Ω} : Same q r w z ↔ Agree j (project q t w) (project q t z) := by
  constructor
  · intro he i hi
    apply Fin.ext
    rw [← num_project, ← num_project]
    exact he _ (h ▸ Finset.mem_image_of_mem _ (mem_past.mpr hi))
  · intro he p hp
    rw [← h] at hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    rw [num_project, num_project, he i (mem_past.mp hi)]

theorem seen_le (q r : ℕ) : seen q r ≤ (inferInstance : MeasurableSpace Ω) := by
  intro s hs
  have he : s = (project q r) ⁻¹' (project q r '' s) := by
    ext w
    refine ⟨fun hw => ⟨w,hw,rfl⟩, ?_⟩
    rintro ⟨z,hz,he⟩
    exact (hs ((same_iff (full q r)).mpr fun i _ => congrFun he i)).mp hz
  rw [he]
  exact (project_meas q r) (Set.to_countable _).measurableSet

def primeHistory (q : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace Ω) where
  seq := seen q
  mono' := fun _ _ h _ hs _ _ hw => hs fun p hp =>
    hw p (mem_primes.mpr ⟨(mem_primes.mp hp).1, (mem_primes.mp hp).2.1.trans h,
      (mem_primes.mp hp).2.2⟩)
  le' := seen_le q

theorem MP_adapted (c : ℝ) (q r : ℕ) : Measurable[primeHistory q r] (MP c q r) := by
  intro s _ w z hw
  have he := M_known c (enum q r) _ ((same_iff (full q r)).mp hw)
  rw [M_prefix c (full q r), M_prefix c (full q r)] at he
  simp only [mem_preimage, he]

theorem deltaP_predictable (c : ℝ) (q p : ℕ) :
    Measurable[primeHistory q (p-1)] (deltaP c q p) := by
  intro s _ w z hw
  have he : UP c q (p-1) w = UP c q (p-1) z := by
    unfold UP
    congr 1
    exact iUnion₂_congr fun i hi => by rw [hw i hi]
  simp only [mem_preimage, deltaP, he]

private theorem finite_test {n : ℕ} {d : Fin n → ℕ}
    (hd : ∀ i, 2 ≤ d i) (hs : ∀ i, 2*c < d i) {g : Sample d → ℝ} (hg : Known j g)
    {m : ℕ} (hj : j ≤ m) (hm : m ≤ n) :
    (𝔼 w, g w * M c d j w) = 𝔼 w, g w * M c d m w := by
  induction m, hj using Nat.le_induction with
  | base => rfl
  | succ m hj ih =>
    rw [ih (by omega)]
    exact (M_test hd hs ⟨m,hm⟩ (g:=g) (fun _ _ h => hg (h.mono hj))).symm

private theorem test_lift (h : (past (len q t) j).image (enum q t) = primes q r)
    {s : Set Ω} (hs : MeasurableSet[primeHistory q r] s) :
    ∃ g : Sample (enum q t) → ℝ, Known j g ∧
      ∀ w, g (project q t w) = s.indicator (fun _ => (1:ℝ)) w := by
  classical
  let A := {z : Sample (enum q t) | ∃ w ∈ s, Agree j (project q t w) z}
  refine ⟨A.indicator (fun _ => 1), ?_, ?_⟩
  · intro u v he
    have ha : u ∈ A ↔ v ∈ A := by
      constructor
      · rintro ⟨w,hw,hz⟩
        exact ⟨w,hw,fun i hi => (hz i hi).trans (he i hi)⟩
      · rintro ⟨w,hw,hz⟩
        exact ⟨w,hw,fun i hi => (hz i hi).trans (he i hi).symm⟩
    simp [indicator, ha]
  · intro w
    have ha : project q t w ∈ A ↔ w ∈ s := by
      refine ⟨?_, fun hw => ⟨w,hw,fun _ _ => rfl⟩⟩
      rintro ⟨z,hz,he⟩
      exact (hs ((same_iff h).mpr he)).mp hz
    simp [indicator, ha]

theorem MP_test (hq : 2*c ≤ q) (hrt : r ≤ t) {s : Set Ω}
    (hs : MeasurableSet[primeHistory q r] s) :
    (∫ w in s, MP c q r w ∂μ) = ∫ w in s, MP c q t w ∂μ := by
  obtain ⟨j,hj,he⟩ := prefix_exists q hrt
  obtain ⟨g,hg,heq⟩ := test_lift he hs
  have hd (i : Fin (len q t)) : 2*c < enum q t i :=
    hq.trans_lt (Nat.cast_lt.mpr (mem_primes.mp (enum_mem i)).1)
  have ht := finite_test enum_ge hd hg hj le_rfl
  rw [← project_integral, ← project_integral] at ht
  have hm := seen_le q r s hs
  rw [← integral_indicator hm, ← integral_indicator hm]
  simpa only [heq, M_prefix c he, M_prefix c (full q t), ← indicator_mul_left, one_mul] using ht

/-- The martingale on the same infinite product space for all upper cutoffs. -/
theorem prime_martingale (hq : 2*c ≤ q) :
    Martingale (MP c q) (primeHistory q) μ := by
  refine martingale_of_setIntegral_eq_succ (fun j => (MP_adapted c q j).stronglyMeasurable)
    (MP_integrable c q) ?_
  exact fun j _ hs => MP_test hq (Nat.le_succ j) hs

/-- Transport the one-coordinate conditional average through a sorted prime projection. -/
theorem project_avg (i : Fin (len q t)) {f : Sample (enum q t) → ℝ}
    (hf : Known (i.val+1) f) :
    μ[fun w => f (project q t w) | primeHistory q (enum q t i - 1)] =ᵐ[μ]
      fun w => avg i f (project q t w) := by
  have : NeZero (enum q t i) := ⟨(mem_primes.mp (enum_mem i)).2.2.ne_zero⟩
  have ha : Measurable[primeHistory q (enum q t i - 1)] (fun w => avg i f (project q t w)) := by
    intro s _ w z hw
    simp only [mem_preimage, known_avg i hf ((same_iff (before i)).mp hw)]
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq ((primeHistory q).le _) (project_integrable f)
    (fun _ _ _ => (project_integrable (avg i f)).integrableOn) ?_
    ha.stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  obtain ⟨g,hg,heq⟩ := test_lift (before i) hs
  have h := test_avg i hg f
  rw [← project_integral, ← project_integral] at h
  have hm := seen_le q _ s hs
  rw [← integral_indicator hm, ← integral_indicator hm]
  have he (l : Sample (enum q t) → ℝ) (x : Ω) :
      g (project q t x) * l (project q t x) =
      s.indicator (fun w => l (project q t w)) x := by
    rw [heq]
    by_cases hx : x ∈ s <;> simp [hx]
  simpa only [he] using h.symm

end PrimeGrid.General
end
