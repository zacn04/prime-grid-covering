module
public import PrimeGrid.General.Finite

/-!
# One product space for all prime windows and all upper cutoffs
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

variable {c : ℝ} {q r t j : ℕ}

def UP (c : ℝ) (q r : ℕ) (w : Ω) : Set ℝ :=
  Icc 0 1 \ ⋃ p ∈ primes q r, cell c p (numerator w p)

def FP (c : ℝ) (q r : ℕ) (w : Ω) := volume.real (UP c q r w)
def ratio (c : ℝ) (q r : ℕ) (w : Ω) := FP c q r w / V (2*c) q r
def deltaP (c : ℝ) (q p : ℕ) (w : Ω) := drift c (UP c q (p-1) w) p
def DP (c : ℝ) (q r : ℕ) (w : Ω) :=
  ∑ p ∈ primes q r, deltaP c q p w / V (2*c) q p
def total (c : ℝ) (q r : ℕ) (w : Ω) :=
  ∑ p ∈ primes q r, |deltaP c q p w| / V (2*c) q p
def MP (c : ℝ) (q r : ℕ) (w : Ω) := ratio c q r w - DP c q r w

theorem UP_finite (c : ℝ) (q r : ℕ) (w : Ω) : volume (UP c q r w) ≠ ∞ :=
  finite_unit sdiff_subset

theorem UP_measurable (c : ℝ) (q r : ℕ) (w : Ω) : MeasurableSet (UP c q r w) :=
  measurableSet_Icc.diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    measurable_cell ..)

theorem FP_nonneg (c : ℝ) (q r : ℕ) (w : Ω) : 0 ≤ FP c q r w := measureReal_nonneg

theorem FP_mono (c : ℝ) {q q' : ℕ} (h : q ≤ q') (r : ℕ) (w : Ω) :
    FP c q r w ≤ FP c q' r w := by
  refine measureReal_mono (fun x hx => ⟨hx.1, fun h' => hx.2 ?_⟩) (UP_finite c q' r w)
  obtain ⟨p,hp,hc⟩ := Set.mem_iUnion₂.mp h'
  exact Set.mem_iUnion₂.mpr ⟨p, mem_primes.mpr ⟨h.trans_lt (mem_primes.mp hp).1,
    (mem_primes.mp hp).2⟩, hc⟩

theorem FP_empty (c : ℝ) (h : r ≤ q) (w : Ω) : FP c q r w = 1 := by
  simp [FP, UP, primes_empty h, Real.volume_real_Icc]

theorem MP_empty (c : ℝ) (h : r ≤ q) (w : Ω) : MP c q r w = 1 := by
  simp [MP, DP, ratio, FP_empty c h, V_empty _ h, primes_empty h]

theorem U_prefix (c : ℝ) (h : (past (len q t) j).image (enum q t) = primes q r) (w : Ω) :
    U c (enum q t) j (project q t w) = UP c q r w := by
  unfold U prefixSet deleted values UP
  rw [← h, Finset.set_biUnion_finset_image]
  congr 1
  refine Set.iUnion₂_congr fun i _ => ?_
  rw [numerator, dite_eq_left (mem_primes.mp (enum_mem i)).2.2]
  rfl

theorem F_prefix (c : ℝ) (h : (past (len q t) j).image (enum q t) = primes q r) (w : Ω) :
    F c (enum q t) j (project q t w) = FP c q r w :=
  congrArg volume.real (U_prefix c h w)

theorem X_prefix (c : ℝ) (h : (past (len q t) j).image (enum q t) = primes q r) (w : Ω) :
    X c (enum q t) j (project q t w) = ratio c q r w := by
  rw [X, ratio, F_prefix c h, v_prefix c h]

theorem delta_prefix (c : ℝ) (i : Fin (len q t)) (w : Ω) :
    delta c (enum q t) i (project q t w) = deltaP c q (enum q t i) w := by
  rw [delta, deltaP, U_prefix c (before i)]

theorem D_prefix (c : ℝ) (h : (past (len q t) j).image (enum q t) = primes q r) (w : Ω) :
    D c (enum q t) j (project q t w) = DP c q r w := by
  rw [D, DP, ← h, Finset.sum_image (enum q t).injective.injOn]
  exact Finset.sum_congr rfl fun i _ => by rw [delta_prefix, v_prefix c (image_past i)]

theorem M_prefix (c : ℝ) (h : (past (len q t) j).image (enum q t) = primes q r) (w : Ω) :
    M c (enum q t) j (project q t w) = MP c q r w := by
  rw [M, MP, D_prefix c h, X_prefix c h]

theorem total_prefix (c : ℝ) (h : (past (len q t) j).image (enum q t) = primes q r) (w : Ω) :
    variation c (enum q t) j (project q t w) = total c q r w := by
  rw [variation, total, ← h, Finset.sum_image (enum q t).injective.injOn]
  exact Finset.sum_congr rfl fun i _ => by rw [delta_prefix, v_prefix c (image_past i)]

theorem full (q t : ℕ) :
    (past (len q t) (len q t)).image (enum q t) = primes q t := by
  rw [past_all, all_indices]

theorem project_integrable (f : Sample (enum q t) → ℝ) :
    Integrable (fun w => f (project q t w)) μ :=
  Integrable.comp_measurable Integrable.of_finite (project_meas q t)

theorem project_integral (f : Sample (enum q t) → ℝ) :
    (∫ w, f (project q t w) ∂μ) = 𝔼 z, f z := by
  have := sample_nonempty (d:=enum q t) enum_ge
  rw [← integral_map (project_meas q t).aemeasurable
    (Measurable.of_discrete (f:=f)).aestronglyMeasurable, project_law, integral_law]

theorem FP_meas (c : ℝ) (q r : ℕ) : Measurable (FP c q r) := by
  have he := funext (F_prefix c (full q r))
  rw [← he]
  exact (Measurable.of_discrete (f:=F c (enum q r) (len q r))).comp (project_meas q r)

theorem MP_meas (c : ℝ) (q r : ℕ) : Measurable (MP c q r) := by
  rw [← funext (M_prefix c (full q r))]
  exact (Measurable.of_discrete (f:=M c (enum q r) (len q r))).comp (project_meas q r)

theorem total_meas (c : ℝ) (q r : ℕ) : Measurable (total c q r) := by
  rw [← funext (total_prefix c (full q r))]
  exact (Measurable.of_discrete (f:=variation c (enum q r) (len q r))).comp (project_meas q r)

theorem MP_integrable (c : ℝ) (q r : ℕ) : Integrable (MP c q r) μ := by
  rw [← funext (M_prefix c (full q r))]
  exact project_integrable _

theorem MP_square_integrable (c : ℝ) (q r : ℕ) : Integrable (fun w => MP c q r w ^ 2) μ := by
  simp_rw [← M_prefix c (full q r)]
  exact project_integrable (q:=q) (t:=r) (fun w => M c (enum q r) (len q r) w ^ 2)

theorem total_integrable (c : ℝ) (q r : ℕ) : Integrable (total c q r) μ := by
  rw [← funext (total_prefix c (full q r))]
  exact project_integrable _

end PrimeGrid.General
end
