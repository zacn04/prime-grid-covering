import PrimeGrid

/-!
Independent restatement of G1–G3. The only proof step is to supply the public theorem
at the requested type. This tests definitional equality with the product law, clipped
intervals, prime windows, exponents, suprema and quantifier order below.
-/

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology
noncomputable section
namespace TargetChecks

abbrev Space := (p : Nat.Primes) → Fin p.val

def law : Measure Space := Measure.infinitePi fun p : Nat.Primes =>
  uniformOn (Set.univ : Set (Fin p.val))

def a (w : Space) (p : ℕ) := if hp : p.Prime then (w ⟨p,hp⟩).val else 0

def mass (c : ℝ) (S : Finset ℕ) (w : Space) : ℝ :=
  volume.real (Icc (0:ℝ) 1 \ ⋃ p ∈ S,
    (Icc (((a w p : ℝ) - c) / (p : ℝ)) (((a w p : ℝ) + c) / (p : ℝ)) ∩ Icc 0 1))

def weight (c : ℝ) (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - 2*c / (p:ℝ))

def window (q r : ℕ) := r.primesLE \ q.primesLE
def realWindow (q r : ℝ) := (Finset.range (⌊r⌋₊ + 1)).filter
  fun p : ℕ => q < (p:ℝ) ∧ (p:ℝ) ≤ r ∧ p.Prime

example (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℕ, 2 ≤ N ∧ 2*c < N ∧ ∀ q ≥ N,
      (∫⁻ w, ⨆ r : ℕ, ⨆ (_ : q ≤ r),
        ENNReal.ofReal |mass c (window q r) w / weight c (window q r) - 1| ∂law) ≤
          ENNReal.ofReal (K / log q) :=
  PrimeGrid.General.prime_maximal c hc

example (c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∃ N : ℝ, 2 ≤ N ∧ 2*c < N ∧ ∀ q ≥ N,
      (∫⁻ w, ⨆ r : ℝ, ⨆ (_ : q ≤ r),
        ENNReal.ofReal |mass c (realWindow q r) w / weight c (realWindow q r) - 1| ∂law) ≤
          ENNReal.ofReal (K / log q) :=
  PrimeGrid.General.real_maximal c hc

def Limit {α : Type} [LinearOrder α] (g : α → α → ℝ) :=
  Tendsto (fun q => ⨆ r : α, ⨆ (_ : q ≤ r), ENNReal.ofReal |g q r - 1|) atTop (𝓝 0)

def Asymptotics (c : ℝ) : Prop :=
  ∀ᵐ w ∂law,
    Limit (fun q r : ℕ => mass c (window q r) w / weight c (window q r)) ∧
    Limit (fun q r : ℕ => mass c (window q r) w / (log q / log r) ^ (2*c)) ∧
    Limit (fun q r : ℝ => mass c (realWindow q r) w / weight c (realWindow q r)) ∧
    Limit (fun q r : ℝ => mass c (realWindow q r) w / (log q / log r) ^ (2*c))

example (c : ℝ) (hc : 0 < c) : Asymptotics c := PrimeGrid.General.joint_limits c hc
example : Asymptotics 1 := PrimeGrid.General.joint_limits 1 one_pos
example : Asymptotics (1/4) := PrimeGrid.General.joint_limits _ (by norm_num)
example : Asymptotics (5/4) := PrimeGrid.General.joint_limits _ (by norm_num)
example : Asymptotics (√2) := PrimeGrid.General.joint_limits _ (by positivity)

end TargetChecks
end
