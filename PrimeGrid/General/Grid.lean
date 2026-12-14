module
public import PrimeGrid.General.Boundary
public import PrimeGrid.Mertens

/-!
# Uniform averages at the two shifted grids
-/

@[expose] public section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal BigOperators
noncomputable section
namespace PrimeGrid.General



/-- The smallest strictly positive translate by an integer. -/
def gap (t : ℝ) := (⌊-t⌋ : ℝ)+1+t

theorem gap_pos (t : ℝ) : 0 < gap t := by
  unfold gap
  linarith [Int.lt_floor_add_one (-t)]

theorem gap_le {u t : ℝ} (hu : 0 < u) (hz : ∃ z : ℤ, u = z+t) : gap t ≤ u := by
  obtain ⟨z,rfl⟩ := hz
  have h : ⌊-t⌋ < z := Int.floor_lt.mpr (by linarith)
  unfold gap
  gcongr
  exact_mod_cast (show ⌊-t⌋+1 ≤ z by omega)

def distEdge (x : ℝ) := min x (1-x)

theorem distEdge_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < distEdge x :=
  lt_min hx.1 (sub_pos.mpr hx.2)

theorem grid_separation {q : ℕ} (hq : 0 < q) (a : ℕ) (t : ℝ)
    (hx : point t q a ∈ Ioo (0:ℝ) 1) :
    min (gap t) (gap (-t)) / q ≤ distEdge (point t q a) := by
  have hq' : (0:ℝ) < q := by positivity
  unfold point at *
  rw [distEdge, le_min_iff, div_le_iff₀ hq', div_le_iff₀ hq', div_mul_cancel₀ _ hq'.ne']
  have hp := (lt_div_iff₀ hq').mp hx.1
  have hm := (div_lt_iff₀ hq').mp hx.2
  constructor
  · exact (min_le_left ..).trans (gap_le (by linarith) ⟨a, by push_cast; rfl⟩)
  · rw [sub_mul, div_mul_cancel₀ _ hq'.ne']
    exact (min_le_right ..).trans (gap_le (by linarith) ⟨(q:ℤ)-a, by push_cast; ring⟩)

def stepConst (t : ℝ) := √(1+1/gap t) + 1
def gridConst (t : ℝ) := stepConst t * √(1+|t|)

theorem step_pos (t : ℝ) : 0 < stepConst t := by
  unfold stepConst
  positivity

theorem grid_pos (t : ℝ) : 0 < gridConst t :=
  mul_pos (step_pos t) (by positivity)

private theorem root_step (a : ℕ) (t : ℝ) :
    1 / √(a+t) ≤ stepConst t * (√((a:ℝ)+1+t) - √(a+t)) := by
  let u := (a:ℝ)+t
  rw [add_right_comm]
  change 1 / √u ≤ stepConst t * (√(u+1) - √u)
  have hd : 0 ≤ √(u+1) - √u := sub_nonneg.mpr (sqrt_le_sqrt (by linarith))
  rcases le_or_gt u 0 with hn|hp
  · rw [sqrt_eq_zero_of_nonpos hn, div_zero]
    rw [sqrt_eq_zero_of_nonpos hn] at hd
    exact mul_nonneg (step_pos t).le hd
  have hg := gap_le (t:=t) hp ⟨a, by simp [u]⟩
  have hg' := gap_pos t
  have he : √(u+1) + √u ≤ stepConst t * √u := by
    rw [stepConst, add_mul, one_mul, ← sqrt_mul (by positivity)]
    apply add_le_add _ le_rfl
    apply sqrt_le_sqrt
    rw [add_mul, one_mul, one_div, inv_mul_eq_div]
    exact add_le_add le_rfl ((one_le_div hg').mpr hg)
  rw [div_le_iff₀ (sqrt_pos.mpr hp)]
  calc
    1 = (√(u+1) + √u) * (√(u+1) - √u) := by
      nlinarith [sq_sqrt hp.le, sq_sqrt (by linarith : 0 ≤ u+1)]
    _ ≤ (stepConst t * √u) * (√(u+1) - √u) := mul_le_mul_of_nonneg_right he hd
    _ = _ := by ring


private theorem root_sum {q : ℕ} (hq : 0 < q) (t : ℝ) :
    ∑ a ∈ Finset.range q, 1 / √((a:ℝ)+t) ≤ gridConst t * √q := by
  apply (Finset.sum_le_sum (s := Finset.range q) fun a _ => root_step a t).trans
  rw [← Finset.mul_sum]
  have he := Finset.sum_range_sub (fun a : ℕ => √((a:ℝ)+t)) q
  push_cast at he
  rw [he, zero_add, gridConst, mul_assoc, ← sqrt_mul (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (step_pos t).le
  apply (sub_le_self _ (sqrt_nonneg _)).trans
  apply sqrt_le_sqrt
  have h : (1:ℝ) ≤ q := by exact_mod_cast hq
  nlinarith [abs_nonneg t, le_abs_self t]

theorem grid_root_sum {q : ℕ} (hq : 0 < q) (t : ℝ) :
    ∑ a : Fin q, 1 / √(point t q a) ≤ gridConst t * q := by
  rw [Fin.sum_univ_eq_sum_range (fun a => 1 / √(point t q a))]
  have he (a : ℕ) : 1 / √(point t q a) = (1 / √((a:ℝ)+t)) * √q := by
    by_cases hu : 0 ≤ (a:ℝ)+t
    · rw [point, sqrt_div hu, div_div_eq_mul_div]
      ring
    · rw [point, sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge hu) (by positivity)), sqrt_eq_zero_of_nonpos (le_of_not_ge hu)]
      simp
  simp_rw [he]
  rw [← Finset.sum_mul]
  apply (mul_le_mul_of_nonneg_right (root_sum hq t) (sqrt_nonneg _)).trans
  rw [mul_assoc, Real.mul_self_sqrt (by positivity)]

theorem grid_rev {q : ℕ} (a : Fin q) (t : ℝ) :
    1 - point t q a = point (1-t) q (Fin.revPerm a) := by
  rw [point, point, Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub a.isLt]
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos a))
  push_cast
  field_simp
  ring

def cutoff (c : ℝ) (Q : ℕ) (x : ℝ) : ℝ := max (Q:ℝ) ((c+2)/distEdge x)

def price (c : ℝ) (Q : ℕ) (x : ℝ) : ℝ :=
  if x ∈ Ioo (0:ℝ) 1 then (log (cutoff c Q x) / log Q) ^ k c else 0

def logConst (c : ℝ) : ℝ := 1 + 2 ^ k c * (k c).factorial * √(c+2)

theorem logConst_pos (c : ℝ) : 0 < logConst c := by unfold logConst; positivity

private theorem log_pow_sqrt {u : ℝ} (hu : 1 ≤ u) (m : ℕ) :
    log u ^ m ≤ 2 ^ m * (m.factorial : ℝ) * √u := by
  have hm := pow_div_factorial_le_exp (log u / 2) (by have := log_nonneg hu; positivity) m
  rw [exp_half, exp_log (by linarith), div_pow, div_div, div_le_iff₀
    (by positivity : (0:ℝ) < 2^m * m.factorial), mul_comm] at hm
  exact hm

variable {c x : ℝ} {Q : ℕ}

theorem price_nonneg (hQ : 2 ≤ Q) (c x : ℝ) : 0 ≤ price c Q x := by
  have hp : (1:ℝ) < Q := by exact_mod_cast hQ
  have hl := log_nonneg (hp.le.trans (le_max_left _ ((c+2)/distEdge x)))
  have := log_nat_pos hQ
  unfold price cutoff
  split <;> positivity

theorem price_le (hc : 0 < c) (hQ : 2 ≤ Q) (hlog : 1 ≤ log Q) (x : ℝ) :
    price c Q x ≤ logConst c * (1 / √x + 1 / √(1-x)) := by
  have hh := logConst_pos c
  unfold price
  split
  case isFalse => positivity
  rename_i hx
  have hd := distEdge_pos hx
  have hr : 1 / √(distEdge x) ≤ 1 / √x + 1 / √(1-x) := by
    rcases min_choice x (1-x) with he|he <;> rw [distEdge, he] <;>
      linarith [show 0 ≤ 1 / √x by positivity, show 0 ≤ 1 / √(1-x) by positivity]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hh.le)
  unfold cutoff
  rcases le_total ((c+2)/distEdge x) (Q:ℝ) with h|h
  · rw [max_eq_left h, div_self (log_nat_pos hQ).ne', one_pow]
    have he : √(distEdge x) ≤ 1 := sqrt_le_one.mpr ((min_le_left ..).trans hx.2.le)
    exact one_le_mul_of_one_le_of_one_le (by unfold logConst; exact le_add_of_nonneg_right (by positivity)) ((one_le_div (by positivity)).mpr he)
  · rw [max_eq_right h]
    have h1 : 1 ≤ (c+2) / distEdge x := le_trans (by exact_mod_cast (show 1 ≤ Q by omega)) h
    apply (pow_le_pow_left₀ (div_nonneg (log_nonneg h1) (by linarith))
      (div_le_self (log_nonneg h1) hlog) (k c)).trans
    apply (log_pow_sqrt h1 _).trans
    rw [sqrt_div (by positivity), logConst, add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    exact le_of_eq (by ring)

def gridBudget (c t : ℝ) := logConst c * (gridConst t + gridConst (1-t))

theorem gridBudget_pos (c t : ℝ) : 0 < gridBudget c t :=
  mul_pos (logConst_pos _) (add_pos (grid_pos _) (grid_pos _))

/-- The zero price given to exterior points means only strictly interior labels
enter this sum. The constant is independent of both the grid and the lower cutoff. -/
theorem grid_average (hc : 0 < c) (hQ : 2 ≤ Q) (hlog : 1 ≤ log Q)
    {q : ℕ} (hq : 0 < q) (t : ℝ) :
    (∑ a : Fin q, price c Q (point t q a)) / q ≤ gridBudget c t := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < q)]
  apply (Finset.sum_le_sum fun (a : Fin q) _ => price_le hc hQ hlog (point t q a)).trans
  rw [← Finset.mul_sum, Finset.sum_add_distrib, gridBudget, mul_assoc, add_mul]
  simp_rw [grid_rev]
  rw [Equiv.sum_comp (Fin.revPerm (n:=q)) (fun a => 1 / √(point (1-t) q a))]
  exact mul_le_mul_of_nonneg_left (add_le_add (grid_root_sum hq _) (grid_root_sum hq _))
    (logConst_pos c).le

end PrimeGrid.General
end
