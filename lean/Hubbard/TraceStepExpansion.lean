module

public import Hubbard.TraceStepNoise
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# First-order terms in the step size

Keep the exact remainder as a continuous function of the step size times
its square. This is preserved under finite sums and products. The Gaussian
moment of a subset of factors contributes at first order precisely when
the subset contains two indices.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
namespace Hubbard.TraceBrownian.Step

def First (f : ℕ → ℂ) (a b : ℂ) : Prop :=
  ∃ r : ℂ → ℂ, Continuous r ∧ ∀ N : ℕ, f N =
    a + (N:ℂ)⁻¹ * b + ((N:ℂ)⁻¹)^2 * r (N:ℂ)⁻¹

namespace First
variable {f g : ℕ → ℂ} {a b c d : ℂ}

theorem exact_linear (a b : ℂ) : First (fun N => a + (N:ℂ)⁻¹ * b) a b :=
  ⟨fun _ => 0, continuous_const, fun _ => by ring⟩

theorem mul (hf : First f a b) (hg : First g c d) :
    First (fun N => f N * g N) (a*c) (b*c + a*d) := by
  obtain ⟨r, hr, hf⟩ := hf
  obtain ⟨s, hs, hg⟩ := hg
  refine ⟨fun z => b*d + r z * (c + z*d) + (a + z*b + z^2 * r z) * s z,
    by fun_prop, fun N => ?_⟩
  dsimp only
  rw [hf, hg]
  ring

theorem sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℂ} {A B : ι → ℂ}
    (h : ∀ i, First (F i) (A i) (B i)) :
    First (fun N => ∑ i ∈ s, F i N) (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  unfold First at h
  choose r hr he using h
  refine ⟨fun z => ∑ i ∈ s, r i z, by fun_prop, fun N => ?_⟩
  simp_rw [he, sum_add_distrib, mul_sum]

theorem bound (hf : First f a b) :
    ∃ C > (0:ℝ), ∀ N : ℕ, 1 ≤ N →
      ‖f N - (a + (N:ℂ)⁻¹ * b)‖ ≤ C / (N:ℝ)^2 := by
  obtain ⟨r, hr, he⟩ := hf
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hr.continuousOn
  refine ⟨|C| + 1, by positivity, fun N hN => ?_⟩
  have hz : (N:ℂ)⁻¹ ∈ Metric.closedBall (0:ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hN)
  rw [he, add_sub_cancel_left, norm_mul, norm_pow, norm_inv, Complex.norm_natCast, inv_pow,
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((hC _ hz).trans
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))) (by positivity)

end First

variable {k : ℕ}

theorem first_drift (a d : Fin k → ℂ) (s : Finset (Fin k)) :
    First (fun N => ∏ i ∈ s, (a i + (N:ℂ)⁻¹ * d i)) (∏ i ∈ s, a i)
      (∑ i ∈ s, d i * ∏ j ∈ s.erase i, a j) := by
  induction s using Finset.induction_on with
  | empty => simpa using First.exact_linear 1 0
  | @insert i s hi ih =>
    have h : (∑ j ∈ s, d j * ∏ l ∈ (insert i s).erase j, a l) =
        a i * ∑ j ∈ s, d j * ∏ l ∈ s.erase j, a l := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [erase_insert_of_ne (show i ≠ j from ne_of_mem_of_not_mem hj hi |>.symm),
        prod_insert (notMem_mono (erase_subset _ _) hi)]
      ring
    simp_rw [prod_insert hi, sum_insert hi, erase_insert hi, h]
    exact (First.exact_linear _ _).mul ih

theorem moment_even (v : Fin k → Fin 3 → ℂ) (s : Finset (Fin k))
    {m : ℕ} (hm : s.card = 2*m) (N : ℕ) :
    (∫ x, ∏ i ∈ s, linear (v i) x ∂noiseLaw N) = ((N:ℂ)⁻¹)^m * moment v s := by
  have hp : 0 ≤ 1 / (N:ℝ) := by positivity
  rw [scaled_moment N _ (Real.sq_sqrt hp), hm, pow_mul, ← Complex.ofReal_pow,
    Real.sq_sqrt hp, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, one_div]

theorem first_moment (v : Fin k → Fin 3 → ℂ) (s : Finset (Fin k)) :
    First (fun N => ∫ x, ∏ i ∈ s, linear (v i) x ∂noiseLaw N)
      (if s = ∅ then 1 else 0) (if s.card = 2 then moment v s else 0) := by
  obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' s.card
  · match m with
    | 0 =>
      have hs := card_eq_zero.mp hm
      subst s
      simpa using First.exact_linear 1 0
    | 1 =>
      have hs : s ≠ ∅ := card_eq_zero.ne.mp (by omega)
      simp_rw [moment_even v s hm, pow_one, ite_eq_right hs, ite_eq_left (show s.card = 2 from hm)]
      simpa using First.exact_linear 0 (moment v s)
    | m+2 =>
      have hs : s ≠ ∅ := card_eq_zero.ne.mp (by omega)
      rw [ite_eq_right hs, ite_eq_right (show s.card ≠ 2 by omega)]
      refine ⟨fun z => z^m * moment v s, by fun_prop, fun N => ?_⟩
      dsimp only
      rw [moment_even v s hm, pow_add]
      ring
  · have hs : s ≠ ∅ := card_eq_zero.ne.mp (by omega)
    rw [ite_eq_right hs, ite_eq_right (show s.card ≠ 2 by omega)]
    refine ⟨fun _ => 0, continuous_const, fun N => ?_⟩
    dsimp only
    rw [scaled_moment N _ (Real.sq_sqrt (by positivity : 0 ≤ 1 / (N:ℝ))) v s,
      moment_odd v s ⟨m, hm⟩]
    ring

/-- Count each two-element subset exactly once, with its smaller index first. -/
theorem sum_pairs (s : Finset (Fin k)) (f : Finset (Fin k) → ℂ) :
    (∑ t ∈ s.powerset, if t.card = 2 then f t else 0) =
      ∑ i ∈ s, ∑ j ∈ s with i < j, f {i,j} := by
  induction s using Finset.induction_on_min with
  | empty => simp
  | insert i s hlt ih =>
    have hi : i ∉ s := fun hi => lt_irrefl _ (hlt i hi)
    have hnew : (∑ t ∈ s.powerset, if (insert i t).card = 2 then f (insert i t) else 0) =
        ∑ j ∈ s, f {i,j} := by
      calc
        _ = ∑ t ∈ s.powerset, if t.card = 1 then f (insert i t) else 0 := by
          refine sum_congr rfl fun t ht => ?_
          rw [card_insert_of_notMem (notMem_of_mem_powerset_of_notMem ht hi)]
          simp
        _ = _ := by rw [← sum_filter, ← powersetCard_eq_filter, powersetCard_one, sum_map]; rfl
    have hfilter (j : Fin k) (hj : j ∈ s) :
        {l ∈ insert i s | j < l} = {l ∈ s | j < l} := by
      rw [filter_insert, ite_eq_right (not_lt_of_ge (hlt j hj).le)]
    rw [sum_powerset_insert hi, ih, hnew, sum_insert hi, filter_insert,
      ite_eq_right (lt_irrefl i), filter_true_of_mem hlt, add_comm]
    congr 1
    exact sum_congr rfl fun j hj => by rw [hfilter j hj]

end Hubbard.TraceBrownian.Step
