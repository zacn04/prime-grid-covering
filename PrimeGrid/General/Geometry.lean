module
public import PrimeGrid.General.Conditional
public import PrimeGrid.General.Topology
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Geometric identifications, endpoint separation, and integer multiplicity
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

variable {c : ℝ} {q p r : ℕ}

theorem beta_integer {m : ℕ} (he : 2*c = m) : beta c = 0 := by
  simp [beta, k, he]

theorem beta_not_int (hc : 0 < c) (hb : 0 < beta c) (z : ℤ) : c ≠ z := by
  intro he
  have hz : 0 < z := by exact_mod_cast (show (0:ℝ) < z by linarith)
  have ht : 2*c = ((2*z.toNat : ℕ):ℝ) := by
    rw [he]
    push_cast
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hz.le]
  exact hb.ne' (beta_integer ht)

def intDist (t : ℝ) := Metric.infDist t (Set.range (Int.cast : ℤ → ℝ))

theorem intDist_le_gap (t : ℝ) : intDist t ≤ gap t := by
  have h := Metric.infDist_le_dist_of_mem (x:=t) (s:=Set.range (Int.cast : ℤ → ℝ))
    (Set.mem_range_self (f:=(Int.cast : ℤ → ℝ)) (-(⌊-t⌋+1)))
  rw [Real.dist_eq] at h
  push_cast at h
  simpa only [intDist, show t - -((⌊-t⌋ : ℝ) + 1) = gap t by unfold gap; ring,
    abs_of_pos (gap_pos _)] using h

theorem intDist_neg (t : ℝ) : intDist (-t) = intDist t := by
  have he (u : ℝ) : intDist (-u) ≤ intDist u := by
    apply (Metric.le_infDist (Set.range_nonempty _)).mpr
    rintro _ ⟨z,rfl⟩
    have h := Metric.infDist_le_dist_of_mem (x:= -u) (s:=Set.range (Int.cast : ℤ → ℝ))
      (Set.mem_range_self (f:=(Int.cast : ℤ → ℝ)) (-z))
    simpa [intDist] using h
  exact le_antisymm (he t) (by simpa using he (-t))

theorem intDist_pos (hc : 0 < c) (hb : 0 < beta c) : 0 < intDist c := by
  apply lt_of_lt_of_le (lt_min (gap_pos c) (gap_pos (-c)))
  apply (Metric.le_infDist (Set.range_nonempty _)).mpr
  rintro _ ⟨z,rfl⟩
  rw [Real.dist_eq]
  rcases (beta_not_int hc hb z).lt_or_gt with h|h
  · rw [abs_of_neg (by linarith)]
    exact (min_le_right ..).trans (gap_le (by linarith) ⟨z, by ring⟩)
  · rw [abs_of_pos (by linarith)]
    exact (min_le_left ..).trans (gap_le (by linarith) ⟨-z, by push_cast; ring⟩)

theorem endpoint_separation {t : ℝ} (ht : t = c ∨ t = -c) (hq : 0 < q) (a : ℕ)
    (hx : point t q a ∈ Ioo (0:ℝ) 1) :
    intDist c / q ≤ distEdge (point t q a) := by
  have he : intDist c = intDist t := by rcases ht with rfl|rfl <;> simp [intDist_neg]
  rw [he]
  apply le_trans _ (grid_separation hq a t hx)
  exact div_le_div_of_nonneg_right (le_min (intDist_le_gap t)
    (by rw [← intDist_neg t]; exact intDist_le_gap _)) (by positivity)

/-- For integer multiplicity even an arbitrary measurable survivor set is allowed. -/
theorem integer_discrepancy (hc : 0 < c) (hb : beta c = 0) (hp : 0 < p)
    {T : Set ℝ} (hu : T ⊆ Icc 0 1) (hm : MeasurableSet T) :
    |(∫ x in T, actual c p x) - 2*c * volume.real T| ≤ edge c / p := by
  have hs := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (by positivity : (p:ℝ) ≠ 0)).ae_eq_comp (h_ae_zero hc hb)
  have he : (fun x : ℝ => g c (p*x)) =ᵐ[volume] fun _ => 2*c := by
    filter_upwards [hs] with x hx
    exact sub_eq_zero.mp hx
  have hh := strip_error hc hp hu hm
  rw [integral_sub (actual_int hc hu p) (g_int hc p hu),
    integral_congr_ae (ae_restrict_of_ae he), setIntegral_const, smul_eq_mul, mul_comm _ (2*c)] at hh
  exact hh

theorem UP_few (hc : 0 < c) (q r : ℕ) (w : Ω) :
    Few (UP c q r w) (components (UP c q r w)) := by
  rw [← U_prefix c (full q r)]
  exact prefix_few hc enum_ge _ _

theorem true_count (hc : 0 < c) (q r : ℕ) (w : Ω) :
    (family (UP c q r w)).Finite ∧
      components (UP c q r w) = (family (UP c q r w)).ncard :=
  ⟨(families_le (UP_few hc q r w)).1, components_eq sdiff_subset (UP_few hc q r w)⟩

theorem topological_bound (hc : 0 < c) (q r : ℕ) (w : Ω) :
    (family (UP c q r w)).ncard ≤
      (marks c c (primes q r) id (numerator w)).card +
      (marks c (-c) (primes q r) id (numerator w)).card + 1 := by
  rw [← (true_count hc q r w).2]
  exact component_bound hc (fun _ hp => (mem_primes.mp hp).2.2.pos) _

theorem expected_topological_count (hc : 0 < c) (hb : 0 < beta c) (h : Ready c q) (r : ℕ) :
    (∫ w, ((family (UP c q r w)).ncard : ℝ) ∂μ) ≤
      1 + labels c * r.primeCounting * V (k c) q r := by
  simpa only [fun w => (true_count hc q r w).2] using prime_expected_components hc hb h r

theorem beta_one : beta 1 = 0 :=
  beta_integer (m:=2) (by norm_num)

theorem small_radius {c : ℝ} (_hc : 0 < c) (hs : c < 1/2) :
    k c = 0 ∧ beta c = 2*c := by
  have he : k c = 0 := Nat.floor_eq_zero.mpr (by linarith)
  exact ⟨he,by simp [beta,he]⟩

theorem small_drift (hc : 0 < c) (hs : c < 1/2) (q : ℕ) (hp : 0 < p) (w : Ω) :
    |deltaP c q p w| ≤ (edge c + (2 * (len q (p-1) : ℝ) + 1)) / p^2 := by
  apply (prime_drift_bound hc q hp w).trans
  have hb : 0 < beta c := by rw [(small_radius hc hs).2]; positivity
  have ht : components (UP c q (p-1) w) ≤ len q (p-1) + len q (p-1) + 1 :=
    component_crude (d:=id) hc (fun _ h => (mem_primes.mp h).2.2.pos) _
  simp only [osc, hb.ne', ↓reduceIte, mul_one, two_mul]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (by exact_mod_cast ht)) (by positivity)

theorem cell_half (p a : ℕ) : cell (1/2) p a = PrimeGrid.cell p a := rfl

theorem half_compatibility (q r : ℕ) (w : Ω) :
    UP (1/2) q r w = PrimeGrid.UP q r w ∧
    FP (1/2) q r w = PrimeGrid.FP q r w ∧
    V (2*(1/2)) q r = PrimeGrid.VP q r := by
  refine ⟨rfl,rfl,?_⟩
  norm_num [V, fac, VP, factor]

end PrimeGrid.General
end
