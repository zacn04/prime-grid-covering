module
public import PrimeGrid.General.History

/-!
# Monotone passage to the infinite upper cutoff
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

variable {c : ℝ} {q r t j : ℕ}

def windowSup (q : ℕ) (f : ℕ → Ω → ℝ) (w : Ω) : ℝ≥0∞ :=
  ⨆ r : ℕ, ⨆ (_ : q ≤ r), ENNReal.ofReal (f r w)

def trunc (q : ℕ) (f : ℕ → Ω → ℝ) (t : ℕ) (w : Ω) : ℝ≥0∞ :=
  ⨆ r : ℕ, ⨆ (_ : q ≤ r), ⨆ (_ : r ≤ q+t), ENNReal.ofReal (f r w)

def Dstar (c : ℝ) (q : ℕ) := windowSup q (total c q)
def martMax (c : ℝ) (q : ℕ) := windowSup q (fun r w => (MP c q r w - 1)^2)
def supLoss (c : ℝ) (q : ℕ) := windowSup q (fun r w => |ratio c q r w - 1|)

variable {f : ℕ → Ω → ℝ}

theorem measurable_window (q : ℕ) (hf : ∀ r, Measurable (f r)) : Measurable (windowSup q f) :=
  Measurable.iSup fun r => Measurable.iSup fun _ => (hf r).ennreal_ofReal

theorem measurable_trunc (q : ℕ) (hf : ∀ r, Measurable (f r)) (t : ℕ) :
    Measurable (trunc q f t) :=
  Measurable.iSup fun r => Measurable.iSup fun _ =>
    Measurable.iSup fun _ => (hf r).ennreal_ofReal

theorem trunc_mono (q : ℕ) (f : ℕ → Ω → ℝ) : Monotone (trunc q f) := by
  intro t u h w
  exact iSup_mono fun r => iSup_mono fun _ => iSup_le fun hr =>
    le_iSup_of_le (hr.trans (Nat.add_le_add_left h q)) le_rfl

theorem trunc_sup (q : ℕ) (f : ℕ → Ω → ℝ) (w : Ω) :
    windowSup q f w = ⨆ t, trunc q f t w := by
  apply le_antisymm
  · exact iSup_le fun r => iSup_le fun h => le_iSup_of_le r <|
      le_iSup_of_le r <| le_iSup_of_le h <| le_iSup_of_le (Nat.le_add_left r q) le_rfl
  · exact iSup_le fun t => iSup_mono fun r => iSup_mono fun _ => iSup_le fun _ => le_rfl

/-- A single transfer lemma for the drift, square maximum, and absolute maximum.
All finite integrals here are of functions on finite probability spaces. -/
theorem window_transfer {A : ℝ} (hf : ∀ r, Measurable (f r))
    (g : (t : ℕ) → Sample (enum q t) → ℝ)
    (hn : ∀ t ≥ q, ∀ w, 0 ≤ g t w)
    (he : ∀ t ≥ q, (𝔼 w, g t w) ≤ A)
    (h : ∀ t ≥ q, ∀ r, q ≤ r → r ≤ t → ∀ w, f r w ≤ g t (project q t w)) :
    (∫⁻ w, windowSup q f w ∂μ) ≤ ENNReal.ofReal A := by
  simp_rw [trunc_sup]
  rw [lintegral_iSup (measurable_trunc q hf) (trunc_mono q f)]
  apply iSup_le
  intro t
  have ht := Nat.le_add_right q t
  have hu (w : Ω) : trunc q f t w ≤ ENNReal.ofReal (g (q+t) (project q (q+t) w)) :=
    iSup_le fun r => iSup_le fun h₁ => iSup_le fun h₂ =>
      ENNReal.ofReal_le_ofReal (h _ ht r h₁ h₂ w)
  apply (lintegral_mono hu).trans
  rw [← ofReal_integral_eq_lintegral_ofReal (project_integrable (g (q+t)))
    (ae_of_all _ (fun _ => hn _ ht _)), project_integral]
  exact ENNReal.ofReal_le_ofReal (he _ ht)

theorem total_nonneg (hq : 2*c ≤ q) (r : ℕ) (w : Ω) : 0 ≤ total c q r w :=
  Finset.sum_nonneg fun _ _ => div_nonneg (abs_nonneg _) (V_pos hq _).le

theorem total_mono (hq : 2*c ≤ q) (w : Ω) : Monotone (fun r => total c q r w) := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hl,hr,hpr⟩ := mem_primes.mp hp
    exact mem_primes.mpr ⟨hl,hr.trans hab,hpr⟩
  · exact fun _ _ _ => div_nonneg (abs_nonneg _) (V_pos hq _).le

theorem DP_le (hq : 2*c ≤ q) (r : ℕ) (w : Ω) :
    ENNReal.ofReal |DP c q r w| ≤ Dstar c q w := by
  rcases le_total r q with hr|hr
  · simp [DP, primes_empty hr]
  refine le_iSup_of_le r (le_iSup_of_le hr (ENNReal.ofReal_le_ofReal ?_))
  unfold DP total
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact Finset.sum_le_sum fun _ _ => by rw [abs_div, abs_of_pos (V_pos hq _)]

theorem Dstar_bound (hc : 0 < c) (h : Good c q) :
    (∫⁻ w, Dstar c q w ∂μ) ≤ ENNReal.ofReal (driftConst c / log q) := by
  refine window_transfer (total_meas c q) (fun t => variation c (enum q t) (len q t))
    (fun _ _ w => ?_) (fun _ ht => variation_bound hc h ht) ?_
  · exact Finset.sum_nonneg fun _ _ =>
      div_nonneg (abs_nonneg _) (v_pos enum_ge (enum_large h) _).le
  · intro t ht r _ hrt w
    rw [total_prefix c (full q t)]
    exact total_mono h.large w hrt

theorem measurable_mart (c : ℝ) (q r : ℕ) :
    Measurable (fun w => (MP c q r w - 1)^2) := ((MP_meas c q r).sub_const _).pow_const _

theorem measurable_error (c : ℝ) (q r : ℕ) :
    Measurable (fun w => |ratio c q r w - 1|) :=
  by simpa only [Real.norm_eq_abs, ratio] using
    (((FP_meas c q r).div_const (V (2*c) q r)).sub_const 1).norm

theorem martingale_maximal (hc : 0 < c) (h : Good c q) :
    (∫⁻ w, martMax c q w ∂μ) ≤ ENNReal.ofReal (varianceConst c / scale q) := by
  refine window_transfer (measurable_mart c q)
    (fun t w => absMax (Y c (enum q t)) (len q t) w ^ 2)
    (fun _ _ _ => sq_nonneg _) (fun _ ht => finite_doob hc h ht) ?_
  intro t _ r _ hrt w
  obtain ⟨j,hj,he⟩ := prefix_exists q hrt
  rw [← M_prefix c he, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _)
    (le_peak (fun k => |Y c (enum q t) k (project q t w)|) hj) _

theorem maximal_bound (hc : 0 < c) (h : Good c q) :
    (∫⁻ w, supLoss c q w ∂μ) ≤ ENNReal.ofReal (C c / log q) := by
  refine window_transfer (measurable_error c q)
    (fun t => maxError c (enum q t))
    (fun _ _ _ => absMax_nonneg ..) (fun _ ht => finite_maximal hc h ht) ?_
  intro t _ r _ hrt w
  obtain ⟨j,hj,he⟩ := prefix_exists q hrt
  rw [← X_prefix c he]
  exact le_peak (fun k => |X c (enum q t) k (project q t w) - 1|) hj

theorem measurable_supLoss (c : ℝ) (q : ℕ) : Measurable (supLoss c q) :=
  measurable_window _ (measurable_error c q)

theorem maximal_eventually (hc : 0 < c) : ∀ᶠ q : ℕ in atTop,
    (∫⁻ w, supLoss c q w ∂μ) ≤ ENNReal.ofReal (C c / log q) :=
  (good hc).mono fun _ h => maximal_bound hc h


def absDrift (c : ℝ) (q : ℕ) (w : Ω) (p : ℕ) : ℝ≥0∞ :=
  if q < p ∧ p.Prime then ENNReal.ofReal (|deltaP c q p w| / V (2*c) q p) else 0

theorem Dstar_series (hq : 2*c ≤ q) (w : Ω) : Dstar c q w = ∑' p, absDrift c q w p := by
  have he (r : ℕ) : ENNReal.ofReal (total c q r w) = ∑ p ∈ primes q r, absDrift c q w p := by
    unfold total
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => div_nonneg (abs_nonneg _) (V_pos hq p).le)]
    exact Finset.sum_congr rfl fun p hp => by
      simp [absDrift, (mem_primes.mp hp).1, (mem_primes.mp hp).2.2]
  unfold Dstar windowSup
  simp_rw [he]
  apply le_antisymm
  · exact iSup_le fun r => iSup_le fun _ => ENNReal.sum_le_tsum _
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let r := max q (S.sup id)
  refine le_iSup_of_le r (le_iSup_of_le (le_max_left ..) ?_)
  have ha : (S.filter fun p => q < p ∧ p.Prime) ⊆ primes q r := by
    intro p hp
    obtain ⟨hm,hl,hpr⟩ := Finset.mem_filter.mp hp
    exact mem_primes.mpr ⟨hl,le_trans (Finset.le_sup (f:=id) hm) (le_max_right ..),hpr⟩
  apply le_trans _ (Finset.sum_le_sum_of_subset ha)
  exact le_of_eq (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => by
    have h : ¬(q < p ∧ p.Prime) := fun hh => hn (Finset.mem_filter.mpr ⟨hp,hh⟩)
    simp [absDrift, h]).symm

theorem integrable_max {g : Ω → ℝ≥0∞} {A : ℝ} (hg : Measurable g)
    (h : (∫⁻ w, g w ∂μ) ≤ ENNReal.ofReal A) :
    (∀ᵐ w ∂μ, g w < ∞) ∧ Integrable (fun w => (g w).toReal) μ := by
  have hf := (lt_of_le_of_lt h ENNReal.ofReal_lt_top).ne
  exact ⟨ae_lt_top hg hf,integrable_toReal_of_lintegral_ne_top hg.aemeasurable hf⟩

theorem maximal_finite (hc : 0 < c) (h : Good c q) :
    ((∀ᵐ w ∂μ, Dstar c q w < ∞) ∧ Integrable (fun w => (Dstar c q w).toReal) μ) ∧
    ((∀ᵐ w ∂μ, martMax c q w < ∞) ∧ Integrable (fun w => (martMax c q w).toReal) μ) ∧
    ((∀ᵐ w ∂μ, supLoss c q w < ∞) ∧ Integrable (fun w => (supLoss c q w).toReal) μ) :=
  ⟨integrable_max (measurable_window q (total_meas c q)) (Dstar_bound hc h),
   integrable_max (measurable_window q (measurable_mart c q)) (martingale_maximal hc h),
   integrable_max (measurable_supLoss c q) (maximal_bound hc h)⟩

/-- G1 for natural cutoffs. The same numerator process is used for every q and r. -/
theorem prime_maximal (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 2 ≤ N ∧ 2*c < N ∧ ∀ q ≥ N,
      (∫⁻ w, ⨆ r : ℕ, ⨆ (_ : q ≤ r),
        ENNReal.ofReal |FP c q r w / V (2*c) q r - 1| ∂μ) ≤ ENNReal.ofReal (K / log q) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (good hc)
  exact ⟨C c,C_pos hc,N,(hN N le_rfl).1.1,by linarith [(hN N le_rfl).2.1],
    fun _ hq => maximal_bound hc (hN _ hq)⟩

end PrimeGrid.General
end
