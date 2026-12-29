module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# The direction fields and scalar equation in Section 9

Polynomial identities on the unit sphere and the deterministic comparison
integral. The field index is the first argument of `noise` after the direction.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Sphere
open Filter Topology

abbrev Direction := Fin 3 → ℝ

def unit (x : Direction) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1

/-- The three columns `eₐ - xₐ x + eₐ × x`. -/
def noise (x : Direction) : Fin 3 → Direction :=
  ![![1-x 0*x 0, -x 0*x 1-x 2, -x 0*x 2+x 1],
    ![-x 1*x 0+x 2, 1-x 1*x 1, -x 1*x 2-x 0],
    ![-x 2*x 0-x 1, -x 2*x 1+x 0, 1-x 2*x 2]]

theorem tangent {x : Direction} (hx : unit x) (a : Fin 3) :
    ∑ i, x i * noise x a i = 0 := by
  have h := congrArg (x a * ·) hx
  fin_cases a <;> simp [Fin.sum_univ_three,noise] at h ⊢ <;> linarith

theorem covariance {x : Direction} (hx : unit x) (i j : Fin 3) :
    ∑ a, noise x a i * noise x a j =
      2 * ((if i = j then 1 else 0) - x i * x j) := by
  have h := congrArg (x i * x j * ·) hx
  unfold unit at hx
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three,noise] at h ⊢ <;> linarith

theorem covariance_trace {x : Direction} (hx : unit x) :
    ∑ i, ∑ a, noise x a i * noise x a i = 4 := by
  simp only [covariance hx,ite_true,Fin.sum_univ_three]
  unfold unit at hx
  linarith

def jac (x v : Direction) : Fin 3 → Direction :=
  ![![-2*x 0*v 0, -v 0*x 1-x 0*v 1-v 2, -v 0*x 2-x 0*v 2+v 1],
    ![-v 1*x 0-x 1*v 0+v 2, -2*x 1*v 1, -v 1*x 2-x 1*v 2-v 0],
    ![-v 2*x 0-x 2*v 0-v 1, -v 2*x 1-x 2*v 1+v 0, -2*x 2*v 2]]

theorem directional (x v : Direction) (a i : Fin 3) :
    HasDerivAt (fun t : ℝ => noise (x + t • v) a i) (jac x v a i) 0 := by
  have h (j : Fin 3) : HasDerivAt (fun t : ℝ => x j + t * v j) (v j) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (x j)
  have h' (j k : Fin 3) : HasDerivAt (fun t : ℝ =>
      -(x j + t * v j) * (x k + t * v k)) (-v j*x k - x j*v k) 0 := by
    refine ((h j).neg.mul (h k)).congr_deriv ?_
    simp only [Pi.neg_apply,zero_mul,add_zero,neg_mul,sub_eq_add_neg]
  have hd (j : Fin 3) : HasDerivAt (fun t : ℝ => 1-(x j + t*v j)*(x j + t*v j))
      (-2*x j*v j) 0 := by
    refine (((h j).mul (h j)).const_sub 1).congr_deriv ?_
    ring
  fin_cases a <;> fin_cases i <;>
    simp only [noise,jac,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    first | exact hd _ | exact (h' _ _).sub (h _) | exact (h' _ _).add (h _)

theorem direction_drift {x : Direction} (hx : unit x) (r : ℝ) (i : Fin 3) :
    r^2/2 * ∑ a, jac x (noise x a) a i = -2*r^2*x i := by
  have he : ∑ a, jac x (noise x a) a i = -4*x i := by
    have h := congrArg (x i * ·) hx
    fin_cases i <;> simp [jac,noise,Fin.sum_univ_three] at h ⊢ <;> linarith
  rw [he]
  ring

theorem logarithm_drift {x : Direction} (hx : unit x) (r : ℝ) :
    r^2/4 * ∑ a, noise x a a = r^2/2 := by
  have he : ∑ a, noise x a a = 2 := by
    simp [noise,Fin.sum_univ_three]
    unfold unit at hx
    linarith
  rw [he]
  ring

def mixed (r s : ℝ) := (1-Real.exp (-2*r^2*s))/(3*r)

theorem mixed_equation {r : ℝ} (hr : 0 < r) (s : ℝ) :
    HasDerivAt (mixed r) (2*r/3 - 2*r^2*mixed r s) s := by
  have h := (((hasDerivAt_id' s).const_mul (-2*r^2)).exp.const_sub 1).div_const (3*r)
  refine h.congr_deriv ?_
  unfold mixed
  field_simp
  ring

def comparison (r : ℝ) := 2*r * ∫ s in (0:ℝ)..1, mixed r s

theorem comparison_formula {r : ℝ} (hr : 0 < r) :
    comparison r = 2/3 * (1 + (Real.exp (-2*r^2)-1)/(2*r^2)) := by
  let F := fun s : ℝ => (s + Real.exp (-2*r^2*s)/(2*r^2))/(3*r)
  have h (s : ℝ) : HasDerivAt F (mixed r s) s := by
    refine (((hasDerivAt_id' s).add
      (((hasDerivAt_id' s).const_mul (-2*r^2)).exp.div_const (2*r^2))).div_const (3*r)).congr_deriv ?_
    unfold mixed
    field_simp
    ring
  rw [comparison,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
      ((show Continuous (mixed r) by unfold mixed; fun_prop).intervalIntegrable _ _)]
  simp only [F,mul_zero,mul_one,zero_add,Real.exp_zero]
  field_simp
  ring

theorem comparison_limit : Tendsto comparison atTop (𝓝 (2/3)) := by
  have ht : Tendsto (fun r : ℝ => 2*r^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop (by norm_num)
  have he : Tendsto (fun r : ℝ => Real.exp (-2*r^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have h := (((he.sub_const 1).div_atTop ht).const_add 1).const_mul (2/3)
  rw [add_zero,mul_one] at h
  exact h.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ hr => (comparison_formula hr).symm)

end Hubbard.Sphere
