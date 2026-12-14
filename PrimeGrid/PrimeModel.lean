module
public import PrimeGrid.Estimates
public import Mathlib.Probability.Independence.InfinitePi

/-!
# One law for all prime windows

The restriction to any injective finite list of primes has its product law.
Sorting each window identifies all earlier upper cutoffs with finite
prefixes. The same prefix identity transfers the products inside A and b.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal
noncomputable section
namespace PrimeGrid

abbrev Ω := (p : Nat.Primes) → Fin p.val

abbrev marginal (p : Nat.Primes) := digit p.val

instance marginal_prob (p : Nat.Primes) : IsProbabilityMeasure (marginal p) := by
  have : NeZero p.val := ⟨p.property.ne_zero⟩
  unfold marginal digit
  infer_instance

def μ : Measure Ω := Measure.infinitePi marginal

instance prime_probability : IsProbabilityMeasure μ := by unfold μ; infer_instance

theorem uniform_digit (p : Nat.Primes) :
    μ.map (fun w => w p) = digit p.val :=
  Measure.infinitePi_map_eval marginal p

theorem independent_digits : iIndepFun (fun p : Nat.Primes => fun w : Ω => w p) μ :=
  iIndepFun_infinitePi (P := marginal) (X := fun _ a => a) (fun _ => measurable_id)

theorem projection_law {n : ℕ} (f : Fin n → Nat.Primes) (hf : Function.Injective f) :
    μ.map (fun w i => w (f i)) = law (fun i => (f i).val) := by
  rw [μ, Measure.map_infinitePi_infinitePi_of_inj hf, Measure.infinitePi_eq_pi, law_eq_pi]

/-- Extend by zero off the primes. Only prime values occur in the unions. -/
def numerator (w : Ω) (p : ℕ) : ℕ := if h : p.Prime then (w ⟨p, h⟩).val else 0

def UP (q r : ℕ) (w : Ω) : Set ℝ :=
  Set.Icc 0 1 \ ⋃ p ∈ primes q r, cell p (numerator w p)
def FP (q r : ℕ) (w : Ω) := volume.real (UP q r w)

theorem UP_finite (q r : ℕ) (w : Ω) : volume (UP q r w) ≠ ∞ :=
  finite_unit Set.sdiff_subset

theorem UP_measurable (q r : ℕ) (w : Ω) : MeasurableSet (UP q r w) :=
  measurableSet_Icc.diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    measurable_cell _ _)

theorem FP_mono {q q' : ℕ} (h : q ≤ q') (r : ℕ) (w : Ω) : FP q r w ≤ FP q' r w := by
  refine measureReal_mono (fun x hx => ⟨hx.1, fun h' => hx.2 ?_⟩) (UP_finite q' r w)
  obtain ⟨p, hp, hc⟩ := Set.mem_iUnion₂.mp h'
  exact Set.mem_iUnion₂.mpr ⟨p, mem_primes.mpr ⟨h.trans_lt (mem_primes.mp hp).1,
    (mem_primes.mp hp).2⟩, hc⟩

theorem FP_nonneg (q r : ℕ) (w : Ω) : 0 ≤ FP q r w := measureReal_nonneg

theorem FP_le_one (q r : ℕ) (w : Ω) : FP q r w ≤ 1 := by
  simpa [FP, Real.volume_real_Icc] using
    (measureReal_mono (μ := volume) (show UP q r w ⊆ Set.Icc 0 1 from Set.sdiff_subset)
      isCompact_Icc.measure_lt_top.ne)

@[simp] theorem primes_empty {q r : ℕ} (h : r ≤ q) : primes q r = ∅ := by
  ext p
  simp only [mem_primes, notMem_empty, iff_false]
  omega

theorem FP_empty {q r : ℕ} (h : r ≤ q) (w : Ω) : FP q r w = 1 := by
  simp [FP, UP, primes_empty h, Real.volume_real_Icc]

theorem VP_empty {q r : ℕ} (h : r ≤ q) : VP q r = 1 := by
  simp [VP, primes_empty h]

abbrev len (q t : ℕ) := (primes q t).card

def enum (q t : ℕ) := (primes q t).orderEmbOfFin (k := len q t) rfl

theorem enum_mem {q t : ℕ} (i : Fin (len q t)) : enum q t i ∈ primes q t :=
  orderEmbOfFin_mem _ rfl i

theorem enum_ge {q t : ℕ} (i : Fin (len q t)) : 2 ≤ enum q t i :=
  (mem_primes.mp (enum_mem i)).2.2.two_le

def idx (q t : ℕ) (i : Fin (len q t)) : Nat.Primes :=
  ⟨enum q t i, (mem_primes.mp (enum_mem i)).2.2⟩

def project (q t : ℕ) (w : Ω) : Sample (enum q t) := fun i => w (idx q t i)

theorem project_meas (q t : ℕ) : Measurable (project q t) :=
  Measurable.of_eval (fun i => measurable_pi_apply (idx q t i))

theorem project_law (q t : ℕ) : μ.map (project q t) = law (enum q t) :=
  projection_law (idx q t) fun _ _ h =>
    (enum q t).injective (congrArg (fun p : Nat.Primes => p.val) h)

theorem enum_surj {q t p : ℕ} (hp : p ∈ primes q t) : ∃ i, enum q t i = p := by
  change p ∈ Set.range (enum q t)
  rw [enum, range_orderEmbOfFin]
  exact hp

theorem image_past {q t : ℕ} (i : Fin (len q t)) :
    (past (len q t) (i.val + 1)).image (enum q t) = primes q (enum q t i) := by
  ext p
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := mem_image.mp h
    have he := mem_primes.mp (enum_mem k)
    exact mem_primes.mpr ⟨he.1, (enum q t).monotone
      (show k ≤ i from Nat.le_of_lt_succ (mem_past.mp hk)), he.2.2⟩
  · intro h
    obtain ⟨h1, h2, h3⟩ := mem_primes.mp h
    obtain ⟨k, rfl⟩ := enum_surj (mem_primes.mpr
      ⟨h1, h2.trans (mem_primes.mp (enum_mem i)).2.1, h3⟩)
    exact mem_image.mpr ⟨k, mem_past.mpr (Nat.lt_succ_of_le
      (show k ≤ i from (enum q t).le_iff_le.mp h2)), rfl⟩

theorem prefix_exists (q : ℕ) {r t : ℕ} (h : r ≤ t) :
    ∃ j ≤ len q t, (past (len q t) j).image (enum q t) = primes q r := by
  rcases (primes q r).eq_empty_or_nonempty with he | he
  · exact ⟨0, Nat.zero_le _, by simp [he]⟩
  · have hp := mem_primes.mp ((primes q r).max'_mem he)
    obtain ⟨i, hi⟩ := enum_surj (mem_primes.mpr ⟨hp.1, hp.2.1.trans h, hp.2.2⟩)
    refine ⟨i.val + 1, i.isLt, ?_⟩
    rw [image_past, hi]
    ext p
    exact ⟨fun hm => mem_primes.mpr ⟨(mem_primes.mp hm).1,
        (mem_primes.mp hm).2.1.trans hp.2.1, (mem_primes.mp hm).2.2⟩,
      fun hm => mem_primes.mpr ⟨(mem_primes.mp hm).1, le_max' _ p hm, (mem_primes.mp hm).2.2⟩⟩

theorem V_prefix {q t r j : ℕ}
    (h : (past (len q t) j).image (enum q t) = primes q r) :
    V (enum q t) j = VP q r := by
  rw [VP, ← h, prod_image (enum q t).injective.injOn]
  rfl

theorem U_prefix {q t r j : ℕ}
    (h : (past (len q t) j).image (enum q t) = primes q r) (w : Ω) :
    U (enum q t) j (project q t w) = UP q r w := by
  unfold U UP
  rw [← h, Finset.set_biUnion_finset_image]
  congr 1
  refine Set.iUnion₂_congr fun i _ => ?_
  rw [numerator, dite_eq_left (mem_primes.mp (enum_mem i)).2.2]
  rfl

theorem F_prefix {q t r j : ℕ}
    (h : (past (len q t) j).image (enum q t) = primes q r) (w : Ω) :
    F (enum q t) j (project q t w) = FP q r w := congrArg volume.real (U_prefix h w)

theorem FP_meas (q r : ℕ) : Measurable (FP q r) := by
  obtain ⟨j, _, hj⟩ := prefix_exists q (le_refl r)
  rw [show FP q r = F (enum q r) j ∘ project q r from (funext (F_prefix hj)).symm]
  exact Measurable.of_discrete.comp (project_meas q r)

theorem A_project (q t : ℕ) : A (enum q t) (len q t) = AP q t := by
  have he : (univ.image (enum q t)) = primes q t := image_orderEmbOfFin_univ _ rfl
  rw [A, past_all, AP, ← he, sum_image (enum q t).injective.injOn]
  exact sum_congr rfl fun i _ => by rw [V_prefix (image_past i)]

theorem b_project (q t : ℕ) : b (enum q t) (len q t) = bP q t := by
  have he : (univ.image (enum q t)) = primes q t := image_orderEmbOfFin_univ _ rfl
  rw [b, past_all, bP, ← he, sum_image (enum q t).injective.injOn]
  exact sum_congr rfl fun i _ => by rw [V_prefix (image_past i)]

end PrimeGrid
end
