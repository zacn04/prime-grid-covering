module
public import PrimeGrid.General.History

/-!
# The geometric estimates and conditional moments on the common infinite law
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

variable {c : ℝ} {q r t j : ℕ}
variable {p : ℕ}

def lostP (c : ℝ) (q p : ℕ) (w : Ω) := hit c (UP c q (p-1) w) p (numerator w p)

theorem lost_prefix (c : ℝ) (i : Fin (len q t)) (w : Ω) :
    lost c (enum q t) i (project q t w) = lostP c q (enum q t i) w := by
  rw [lost, lostP, U_prefix c (before i), num_project]

theorem prime_location (h : q < p) (hp : p.Prime) :
    ∃ i, enum q p i = p := enum_surj (mem_primes.mpr ⟨h,le_rfl,hp⟩)

theorem FP_integrable (c : ℝ) (q p : ℕ) : Integrable (FP c q p) μ := by
  rw [← funext (F_prefix c (full q p))]
  exact project_integrable _

theorem lost_integrable (c : ℝ) (h : q < p) (hp : p.Prime) : Integrable (lostP c q p) μ := by
  obtain ⟨i,he⟩ := prime_location h hp
  simpa only [lost_prefix, he] using project_integrable (lost c (enum q p) i)

theorem deltaP_integrable (c : ℝ) (h : q < p) (hp : p.Prime) : Integrable (deltaP c q p) μ := by
  obtain ⟨i,he⟩ := prime_location h hp
  simpa only [delta_prefix, he] using project_integrable (delta c (enum q p) i)

theorem prime_condExp_hit (c : ℝ) (h : q < p) (hp : p.Prime) :
    μ[lostP c q p | primeHistory q (p-1)] =ᵐ[μ]
      fun w => (∫ x in UP c q (p-1) w, actual c p x) / p := by
  obtain ⟨i,he⟩ := prime_location h hp
  have hf : Known (i.val+1) (lost c (enum q p) i) := fun _ _ h => by
    rw [lost, lost, U_known c (h.mono (Nat.le_succ _)), h i (Nat.lt_succ_self _)]
  have hu := project_avg i hf
  simp only [lost_prefix, avg, lost_update, mean_hit c enum_ge] at hu
  simpa only [U_prefix c (before i), he] using hu

theorem prime_condExp_F (c : ℝ) (h : q < p) (hp : p.Prime) :
    μ[FP c q p | primeHistory q (p-1)] =ᵐ[μ]
      fun w => fac (2*c) p * FP c q (p-1) w + deltaP c q p w := by
  obtain ⟨i,he⟩ := prime_location h hp
  have hu := project_avg i (F_known c (enum q p) _)
  simpa only [F_prefix c (image_past i), conditional_F c enum_ge,
    F_prefix c (before i), delta_prefix, he] using hu

def primeCenter (c : ℝ) (q p : ℕ) (w : Ω) :=
  fac (2*c) p * FP c q (p-1) w + deltaP c q p w

theorem prime_centered (hc : 0 < c) (h : q < p) (hp : p.Prime) :
    μ[fun w => (FP c q p w - primeCenter c q p w)^2 | primeHistory q (p-1)]
      ≤ᵐ[μ] fun w => edge c * FP c q (p-1) w / (p:ℝ)^2 := by
  obtain ⟨i,he⟩ := prime_location h hp
  let d := enum q p
  let f := fun z => (F c d (i.val+1) z - avg i (F c d (i.val+1)) z)^2
  have hk := known_avg i (F_known c d (i.val+1))
  have hf : Known (i.val+1) f := by
    intro u v h
    simp only [f, F_known c d _ h, hk (h.mono (Nat.le_succ _))]
  have hav (z : Sample d) : avg i f z ≤ edge c * F c d i z / (d i:ℝ)^2 := by
    rw [avg]
    simp only [f, show ∀ a, avg i (F c d (i.val+1)) (Function.update z i a) =
      avg i (F c d (i.val+1)) z from fun a => hk (update_agree i z a)]
    exact conditional_variance hc enum_ge i z
  have hh := (project_avg i hf).le.trans (ae_of_all μ fun w => hav (project q p w))
  simpa only [primeCenter, f, d, F_prefix c (image_past i), conditional_F c enum_ge,
    F_prefix c (before i), delta_prefix, he] using hh

theorem prime_centered_integrable (c : ℝ) (h : q < p) (hp : p.Prime) :
    Integrable (fun w => (FP c q p w - primeCenter c q p w)^2) μ := by
  obtain ⟨i,he⟩ := prime_location h hp
  have hi := project_integrable (q:=q) (t:=p)
    (fun z => (F c (enum q p) (i.val+1) z - avg i (F c (enum q p) (i.val+1)) z)^2)
  simpa only [primeCenter, F_prefix c (image_past i), conditional_F c enum_ge,
    F_prefix c (before i), delta_prefix, he] using hi

theorem prime_condExp_variance (hc : 0 < c) (h : q < p) (hp : p.Prime) :
    μ[fun w => (FP c q p w - μ[FP c q p | primeHistory q (p-1)] w)^2 | primeHistory q (p-1)]
      ≤ᵐ[μ] fun w => edge c * FP c q (p-1) w / (p:ℝ)^2 := by
  refine Filter.EventuallyLE.trans (condExp_congr_ae ?_).le (prime_centered hc h hp)
  filter_upwards [prime_condExp_F c h hp] with w hw
  simp only [hw, primeCenter]

theorem prime_condExp_square_integrable (c : ℝ) (h : q < p) (hp : p.Prime) :
    Integrable (fun w => (FP c q p w - μ[FP c q p | primeHistory q (p-1)] w)^2) μ := by
  apply (prime_centered_integrable c h hp).congr
  filter_upwards [prime_condExp_F c h hp] with w hw
  simp only [hw, primeCenter]

theorem prime_components_integrable (c : ℝ) (q r : ℕ) :
    Integrable (fun w => (components (UP c q r w) : ℝ)) μ := by
  simp_rw [← U_prefix c (full q r)]
  exact project_integrable (q:=q) (t:=r) (fun z => (components (U c (enum q r) (len q r) z) : ℝ))

theorem prime_expected_components (hc : 0 < c) (hb : 0 < beta c) (h : Ready c q) (r : ℕ) :
    (∫ w, (components (UP c q r w) : ℝ) ∂μ) ≤
      1 + labels c * r.primeCounting * V (k c) q r := by
  simp_rw [← U_prefix c (full q r)]
  rw [project_integral (q:=q) (t:=r) (fun z => (components (U c (enum q r) (len q r) z) : ℝ))]
  exact expected_components hc hb h enum_ge (enum q r).injective (full q r)

theorem prime_drift_bound (hc : 0 < c) (q : ℕ) (hp : 0 < p) (w : Ω) :
    |deltaP c q p w| ≤ (edge c + components (UP c q (p-1) w) * osc c) / p^2 := by
  rw [deltaP, ← U_prefix c (full q (p-1))]
  exact prefix_drift hc hp enum_ge _ _

theorem prime_drift_integer (hc : 0 < c) (hb : beta c = 0) (q : ℕ) (hp : 0 < p) (w : Ω) :
    |deltaP c q p w| ≤ edge c / p^2 := by
  simpa [osc, hb] using prime_drift_bound hc q hp w

end PrimeGrid.General
end
