module

public import Hubbard.TraceDriftPoly
public import Hubbard.TraceNodes
import Mathlib.Analysis.Complex.Liouville

/-!
# Bounded real samples for drift derivatives at zero

Use equispaced nodes in `[-1,1]`. On the unit circle each numerator
factor of a Lagrange basis polynomial has norm at most two. The exact
denominator and Cauchy's estimate give a cost of `r! * exp (2*q)` for
the `r`-th derivative, independently of the sample path.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
namespace Hubbard.TraceSystem
open TraceBrownian

def driftUnitNode (q : ℕ) (i : Fin (q+1)) : ℝ := TraceNodes.node (1/2) q i

def driftUnitBasis (q : ℕ) (i : Fin (q+1)) : Polynomial ℂ :=
  Lagrange.basis univ (fun j => (driftUnitNode q j : ℂ)) i

def driftUnitWeight (q r : ℕ) (i : Fin (q+1)) : ℂ :=
  (Polynomial.derivative^[r] (driftUnitBasis q i)).eval 0

theorem abs_driftUnitNode_le (q : ℕ) (i : Fin (q+1)) : |driftUnitNode q i| ≤ 1 := by
  cases q with
  | zero => norm_num [driftUnitNode, TraceNodes.node]
  | succ q =>
    simpa [driftUnitNode] using
      TraceNodes.abs_node_le (by norm_num : (0:ℝ) < 1/2) (Nat.succ_pos q) i

theorem driftUnitNode_injective (q : ℕ) :
    Function.Injective (fun i => (driftUnitNode q i : ℂ)) := by
  cases q with
  | zero => exact fun _ _ _ => Fin.ext (by omega)
  | succ q =>
    exact Complex.ofReal_injective.comp
      (TraceNodes.node_injective (by norm_num : (0:ℝ) < 1/2) (Nat.succ_pos q))

theorem norm_eval_driftUnitBasis_le (q : ℕ) (i : Fin (q+1)) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(driftUnitBasis q i).eval z‖ ≤ ((q:ℝ)^q / q.factorial) * q.choose i.val := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have he : univ.erase i = ∅ := by
      refine eq_empty_of_forall_notMem fun j hj => (mem_erase.mp hj).1 ?_
      exact Fin.ext (by omega)
    rw [driftUnitBasis, Lagrange.basis, he, prod_empty]
    simp
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have he : (driftUnitBasis q i).eval z =
      ∏ j ∈ univ.erase i,
        (z - (driftUnitNode q j : ℂ)) / ((driftUnitNode q i : ℂ) - driftUnitNode q j) := by
    rw [driftUnitBasis, Lagrange.basis, Polynomial.eval_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv, mul_comm]
  have hn : (∏ j ∈ univ.erase i, ‖z - (driftUnitNode q j : ℂ)‖) ≤ (2:ℝ)^q := by
    have h (j : Fin (q+1)) : ‖z - (driftUnitNode q j : ℂ)‖ ≤ 2 := by
      refine (norm_sub_le ..).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_driftUnitNode_le q j]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => h j)).trans_eq ?_
    simp [card_erase_of_mem]
  have hd : (∏ j ∈ univ.erase i, ‖(driftUnitNode q i : ℂ) - driftUnitNode q j‖) =
      (2 / (q:ℝ))^q * ((i.val.factorial : ℝ) * (q-i.val).factorial) := by
    unfold driftUnitNode
    rw [TraceNodes.denominator (by norm_num : (0:ℝ) < 1/2) hq i,
      show (4:ℝ) * (1/2) = 2 by norm_num]
  rw [he, Complex.norm_prod]
  simp only [Complex.norm_div, prod_div_distrib, hd]
  refine (div_le_div_of_nonneg_right hn (by positivity)).trans_eq ?_
  rw [div_mul_eq_div_div, ← div_pow, show 2 / (2 / (q:ℝ)) = q by field_simp]
  have hfac : (q.choose i.val : ℝ) * ((i.val.factorial : ℝ) * (q-i.val).factorial) =
      (q.factorial : ℝ) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ i.isLt)
  rw [div_eq_iff (by positivity), mul_assoc, hfac, div_mul_cancel₀ _ (by positivity)]

private theorem iteratedDeriv_eval_complex (P : Polynomial ℂ) (r : ℕ) :
    iteratedDeriv r (fun z : ℂ => P.eval z) =
      fun z : ℂ => (Polynomial.derivative^[r] P).eval z := by
  induction r with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ r ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

theorem norm_driftUnitWeight_le (q r : ℕ) (i : Fin (q+1)) :
    ‖driftUnitWeight q r i‖ ≤ (r.factorial : ℝ) * (((q:ℝ)^q / q.factorial) * q.choose i.val) := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (c := 0) r (by norm_num : (0:ℝ) < 1) (driftUnitBasis q i).differentiable.diffContOnCl
    (fun z hz => norm_eval_driftUnitBasis_le q i (z := z)
      (by simpa only [Metric.mem_sphere, dist_zero_right] using hz.le))
  simpa only [driftUnitWeight, iteratedDeriv_eval_complex, one_pow, div_one] using h

theorem sum_norm_driftUnitWeight_le (q r : ℕ) :
    ∑ i, ‖driftUnitWeight q r i‖ ≤ (r.factorial : ℝ) * Real.exp (2 * (q:ℝ)) := by
  have hs : (∑ i : Fin (q+1), (q.choose i.val : ℝ)) = (2:ℝ)^q := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => q.choose i), Nat.sum_range_choose]
    push_cast
    rfl
  refine (sum_le_sum (fun i _ => norm_driftUnitWeight_le q r i)).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, hs, div_mul_eq_mul_div, mul_comm ((q:ℝ)^q), ← mul_pow]
  exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) q) (by positivity)

/-- Reproduce a real derivative at zero from bounded real samples of a complex polynomial. -/
theorem driftUnit_reproduce (q r : ℕ) (P : Polynomial ℂ) (hp : P.natDegree ≤ q) :
    iteratedDeriv r (fun ξ : ℝ => P.eval (ξ:ℂ)) 0 =
      ∑ i, driftUnitWeight q r i * P.eval (driftUnitNode q i : ℂ) := by
  have hd : P.degree < ↑(univ : Finset (Fin (q+1))).card := by
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    rw [card_univ, Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hp
  have h := congrArg (fun p : Polynomial ℂ => (Polynomial.derivative^[r] p).eval 0)
    (Lagrange.eq_interpolate (driftUnitNode_injective q).injOn hd)
  simp only [iteratedDeriv_eval_real, Complex.ofReal_zero]
  refine h.trans ?_
  simp only [Lagrange.interpolate_apply, Polynomial.iterate_derivative_sum,
    Polynomial.iterate_derivative_C_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, driftUnitWeight, driftUnitBasis]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem ae_iteratedDeriv_X_unit :
    ∀ᵐ ω ∂prob, ∀ q r : ℕ, iteratedDeriv r (fun ξ => X q ξ ω) 0 =
      ∑ i, driftUnitWeight q r i * X q (driftUnitNode q i) ω := by
  filter_upwards [ae_all_X_eq_eval] with ω hω
  intro q r
  simp_rw [hω q]
  exact driftUnit_reproduce q r _ (natDegree_XPoly q ω)

theorem ae_deriv_X_unit (q : ℕ) :
    ∀ᵐ ω ∂prob, deriv (fun ξ => X q ξ ω) 0 =
      ∑ i, driftUnitWeight q 1 i * X q (driftUnitNode q i) ω := by
  filter_upwards [ae_iteratedDeriv_X_unit] with ω hω
  simpa only [iteratedDeriv_one] using hω q 1

theorem drift_deriv_bound (q : ℕ) :
    ∃ (xi : Fin (q+1) → ℝ) (c : Fin (q+1) → ℂ),
      (∀ i, |xi i| ≤ 1) ∧ (∑ i, ‖c i‖) ≤ Real.exp (5 * ((q:ℝ) + 1)) ∧
      ∀ᵐ ω ∂prob, deriv (fun ξ : ℝ => X q ξ ω) 0 = ∑ i, c i * X q (xi i) ω := by
  refine ⟨driftUnitNode q, driftUnitWeight q 1, abs_driftUnitNode_le q, ?_, ae_deriv_X_unit q⟩
  have h := sum_norm_driftUnitWeight_le q 1
  rw [Nat.factorial_one, Nat.cast_one, one_mul] at h
  exact h.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) q]))

end Hubbard.TraceSystem
