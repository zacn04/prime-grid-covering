module
public import PrimeGrid.General.Grid
public import PrimeGrid.General.Product

/-!
# Exposure probabilities under the actual product of uniform digit laws
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General

open Function
variable {n : ℕ} {d : Fin n → ℕ} {S : Finset (Fin n)}
variable {c x : ℝ} {q r p : ℕ}

def free (c x : ℝ) (p : ℕ) (a : Fin p) : ℝ := if |p*x - a.val| < c then 0 else 1
def survive (c x : ℝ) (S : Finset (Fin n)) (w : Sample d) :=
  ∏ i ∈ S, free c x (d i) (w i)

def avoid (c x : ℝ) (p : ℕ) : ℝ := 𝔼 a : Fin p, free c x p a

theorem free_nonneg (c x : ℝ) (p : ℕ) (a : Fin p) : 0 ≤ free c x p a := by
  unfold free
  split <;> norm_num

theorem survive_update {i : Fin n} (hi : i ∉ S) (w : Sample d) (a : Fin (d i)) (c x : ℝ) :
    survive c x S (update w i a) = survive c x S w := by
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [update_of_ne (by rintro rfl; exact hi hj)]

theorem survive_mean (hd : ∀ i, 2 ≤ d i) (S : Finset (Fin n)) (c x : ℝ) :
    (𝔼 w : Sample d, survive c x S w) = ∏ i ∈ S, avoid c x (d i) := by
  have : Nonempty (Sample d) := sample_nonempty hd
  induction S using Finset.induction_on with
  | empty => simp [survive]
  | @insert i S hi ih =>
    have : NeZero (d i) := ⟨by have := hd i; omega⟩
    have he (w : Sample d) (a : Fin (d i)) : survive c x (insert i S) (update w i a) =
        free c x (d i) a * survive c x S w := by
      rw [survive, Finset.prod_insert hi, update_self, ← survive_update hi w a]
      rfl
    rw [Finset.prod_insert hi, ← ih, ← resample i (fun w : Sample d => survive c x (insert i S) w)]
    simp_rw [avg, he, ← Finset.expect_mul, ← Finset.mul_expect]
    rfl

theorem avoid_eq (c x : ℝ) (hp : 0 < p) :
    avoid c x p = 1 - (strictChoices c p x).card / (p : ℝ) := by
  have : NeZero p := ⟨hp.ne'⟩
  have he (a : Fin p) : free c x p a = 1 - (if |p*x - a.val| < c then (1:ℝ) else 0) := by
    unfold free
    split <;> simp
  simp_rw [avoid, he, Finset.expect_sub_distrib, Fintype.expect_const,
    Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_boole]
  rfl

def after (H : ℕ) (s : ℝ) (p : ℕ) := if H < p then fac s p else 1

theorem cutoff_ge (c x : ℝ) (q : ℕ) : q ≤ ⌊cutoff c q x⌋₊ :=
  Nat.le_floor (le_max_left ..)

theorem avoid_le (hb : 0 < beta c) (hx : x ∈ Ioo (0:ℝ) 1)
    (hp : 0 < p) (q : ℕ) :
    avoid c x p ≤ after ⌊cutoff c q x⌋₊ (k c) p := by
  rw [avoid_eq _ _ hp, after]
  split
  · rename_i hh
    have hu := (Nat.floor_lt (by exact le_trans (Nat.cast_nonneg _) (le_max_left ..) : 0 ≤ cutoff c q x)).mp hh
    have he := (div_lt_iff₀ (distEdge_pos hx)).mp (lt_of_le_of_lt (le_max_right ..) hu)
    have hl := mul_le_mul_of_nonneg_left (show distEdge x ≤ x from min_le_left ..)
      (Nat.cast_nonneg p)
    have hr := mul_le_mul_of_nonneg_left (show distEdge x ≤ 1-x from min_le_right ..)
      (Nat.cast_nonneg p)
    have h := strict_count (p:=p) (x:=x) hb (by linarith) (by linarith)
    exact sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) _
  · exact sub_le_self _ (by positivity)

theorem after_prod {H : ℕ} (s : ℝ) (hq : q ≤ H) (r : ℕ) :
    ∏ p ∈ primes q r, after H s p = V s H r := by
  have he : (primes q r).filter (fun p => H < p) = primes H r := by
    ext p
    simp only [Finset.mem_filter, mem_primes]
    grind
  rw [V, ← he, Finset.prod_filter]
  rfl

theorem cutoff_product (hq : 2 ≤ q) (hk : (k c : ℝ) ≤ q) (hv : Comparison (k c) q)
    (hx : x ∈ Ioo (0:ℝ) 1) (r : ℕ) :
    V (k c) ⌊cutoff c q x⌋₊ r ≤ 2 * V (k c) q r * price c q x := by
  let H := ⌊cutoff c q x⌋₊
  have hH : q ≤ H := cutoff_ge ..
  have he : V (k c) q H * V (k c) H r ≤ V (k c) q r := by
    rcases le_total H r with hl|hl
    · exact (V_chain _ hH hl).symm.le
    · rw [V_empty _ hl, mul_one]
      exact V_anti (by positivity) hk hl
  have hp := V_pos hk H
  have ht : V (k c) H r ≤ V (k c) q r * (V (k c) q H)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hp, mul_comm]
    exact he
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (inv_V_bound hq hv hH) (V_pos hk r).le)
  rw [rpow_natCast, ← mul_assoc, mul_comm _ (2:ℝ)] at ht'
  apply ht'.trans
  simp only [price, hx, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (V_pos hk r).le)
  have hq' := log_nat_pos hq
  have hH' := log_nat_pos (hq.trans hH)
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ hq'.le
  exact log_le_log (Nat.cast_pos.mpr (by omega))
    (Nat.floor_le (le_trans (Nat.cast_nonneg _) (le_max_left ..)))

theorem remaining_product (hb : 0 < beta c) (hq : 2 ≤ q) (hk : 2*(k c : ℝ) ≤ q)
    (hv : Comparison (k c) q) (hd : ∀ i, 2 ≤ d i) (hm : Function.Injective d)
    (he : S.image d = primes q r) {i : Fin n} (hi : i ∈ S) (hx : x ∈ Ioo (0:ℝ) 1) :
    (𝔼 w : Sample d, survive c x (S.erase i) w) ≤ 4 * V (k c) q r * price c q x := by
  let f := after ⌊cutoff c q x⌋₊ (k c)
  have hfac (j : Fin n) (hj : j ∈ S) : 1/2 ≤ f (d j) := by
    have ht : d j ∈ primes q r := he ▸ Finset.mem_image_of_mem d hj
    unfold f after
    split
    · exact fac_half (hk.trans (Nat.cast_le.mpr (mem_primes.mp ht).1.le))
        (mem_primes.mp ht).2.2.pos
    · norm_num
  have hfull : ∏ j ∈ S, f (d j) = V (k c) ⌊cutoff c q x⌋₊ r := by
    rw [← Finset.prod_image hm.injOn, he]
    exact after_prod _ (cutoff_ge ..) _
  have he' : 0 ≤ ∏ j ∈ S.erase i, f (d j) :=
    Finset.prod_nonneg fun j hj => (show (0:ℝ) ≤ 1/2 by norm_num).trans
      (hfac j (Finset.mem_of_mem_erase hj))
  rw [survive_mean hd]
  apply le_trans (b := ∏ j ∈ S.erase i, f (d j))
  · refine Finset.prod_le_prod₀ (fun j _ =>
      Finset.expect_nonneg (fun _ _ => free_nonneg ..)) (fun j _ =>
        avoid_le hb hx (lt_of_lt_of_le (by decide) (hd j)) q)
  have heq := Finset.mul_prod_erase S (fun j => f (d j)) hi
  rw [hfull] at heq
  have hu := cutoff_product hq (by have := Nat.cast_nonneg (α:=ℝ) (k c); linarith) hv hx r
  nlinarith [mul_le_mul_of_nonneg_right (hfac i hi) he']

abbrev values (w : Sample d) : Fin n → ℕ := fun i => (w i).val

open scoped Classical

def exposedFlag (c t : ℝ) (S : Finset (Fin n)) (i : Fin n) (w : Sample d) : ℝ :=
  if Exposed c S d (values w) (point t (d i) (w i)) then 1 else 0

theorem flag_update (c t : ℝ) (i : Fin n) (w : Sample d) (a : Fin (d i)) :
    exposedFlag c t S i (update w i a) ≤
      if point t (d i) a ∈ Ioo (0:ℝ) 1 then survive c (point t (d i) a) (S.erase i) w else 0 := by
  unfold exposedFlag
  rw [update_self]
  split
  · rename_i h
    simp only [h.1, ↓reduceIte]
    apply le_of_eq
    symm
    apply Finset.prod_eq_one
    intro j hj
    obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hj
    have ht := h.2 j hm
    unfold values at ht
    rw [update_of_ne hne] at ht
    simp [free, ht.not_gt]
  · split
    · exact Finset.prod_nonneg fun j _ => free_nonneg ..
    · exact le_rfl

/-- Conditioning on an arbitrary fixed digit at i by resampling that coordinate. -/
theorem exposed_conditional (hb : 0 < beta c) (hq : 2 ≤ q) (hk : 2*(k c : ℝ) ≤ q)
    (hv : Comparison (k c) q) (hd : ∀ i, 2 ≤ d i) (hm : Function.Injective d)
    (he : S.image d = primes q r) {i : Fin n} (hi : i ∈ S) (a : Fin (d i)) (t : ℝ) :
    (𝔼 w : Sample d, exposedFlag c t S i (update w i a)) ≤
      4 * V (k c) q r * price c q (point t (d i) a) := by
  apply (Finset.expect_le_expect (s:=Finset.univ)
    (fun (w : Sample d) _ => flag_update (S:=S) c t i w a)).trans
  by_cases hx : point t (d i) a ∈ Ioo (0:ℝ) 1
  · simp only [hx, ↓reduceIte]
    exact remaining_product hb hq hk hv hd hm he hi hx
  · simp [hx, price]

end PrimeGrid.General
end
