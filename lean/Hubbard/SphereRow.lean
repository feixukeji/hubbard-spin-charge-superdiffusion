module

public import Hubbard.SphereRowAlgebra

/-!
# First and second derivatives of the row direction and logarithmic length

The two quadratic polynomials in a normalized coordinate have the same
length scale. After cancelling it the denominator has constant term one.
Only local nonvanishing at zero is needed to differentiate twice.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Sphere
namespace RowCalc

/-- Quadratic with specified value, first derivative and second derivative at zero. -/
def quad (x y z t : ℝ) := x + t*y + t^2/2*z

private theorem dquad (x y z t : ℝ) : HasDerivAt (quad x y z) (y + t*z) t := by
  have h := hasDerivAt_id' t
  refine (((h.mul_const y).const_add x).fun_add
    (((h.fun_pow 2).div_const 2).mul_const z)).congr_deriv ?_
  norm_num

private theorem dlinear (y z : ℝ) :
    HasDerivAt (fun t : ℝ => y + t*z) z 0 := by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const z).const_add y

private theorem ratio_derivatives (x y z a : ℝ) :
    let f := fun t => quad x (y+a*x) z t / quad 1 a 1 t
    HasDerivAt f y 0 ∧ iteratedDeriv 2 f 0 = z - x - 2*a*y := by
  let P := quad x (y+a*x) z
  let Q := quad 1 a 1
  let P' := fun t : ℝ => (y+a*x) + t*z
  let Q' := fun t : ℝ => a + t*1
  have hp (t) : HasDerivAt P (P' t) t := dquad _ _ _ _
  have hq (t) : HasDerivAt Q (Q' t) t := dquad _ _ _ _
  have hp' : HasDerivAt P' z 0 := dlinear _ _
  have hq' : HasDerivAt Q' 1 0 := dlinear _ _
  have h0 : Q 0 ≠ 0 := by simp [Q,quad]
  change HasDerivAt (P / Q) y 0 ∧ iteratedDeriv 2 (P / Q) 0 = _
  constructor
  · refine ((hp 0).div (hq 0) h0).congr_deriv ?_
    simp [P,Q,P',Q',quad]
    ring
  · have he : deriv (P / Q) =ᶠ[𝓝 0] (P' * Q - P * Q') / Q^2 := by
      filter_upwards [(hq 0).continuousAt.eventually_ne h0] with t ht
      exact ((hp t).div (hq t) ht).deriv
    have hd := ((hp'.mul (hq 0)).sub ((hp 0).mul hq')).div ((hq 0).pow 2) (pow_ne_zero 2 h0)
    rw [iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq,hd.deriv]
    simp [P,Q,P',Q',quad]
    ring

private theorem log_derivatives {s : ℝ} (hs : 0 < s) (a : ℝ) :
    let f := fun t => Real.log (s * quad 1 a 1 t) / 2
    HasDerivAt f (a/2) 0 ∧ iteratedDeriv 2 f 0 = (1-a^2)/2 := by
  let Q := fun t => s * quad 1 a 1 t
  let Q' := fun t : ℝ => s * (a + t*1)
  have hq (t) : HasDerivAt Q (Q' t) t := (dquad 1 a 1 t).const_mul s
  have hq' : HasDerivAt Q' (s*1) 0 := (dlinear a 1).const_mul s
  have h0 : Q 0 ≠ 0 := by simpa [Q,quad] using hs.ne'
  let f := fun t => Real.log (Q t) / 2
  have hf (t) (ht : Q t ≠ 0) : HasDerivAt f (Q' t / Q t / 2) t :=
    ((hq t).log ht).div_const 2
  change HasDerivAt f (a/2) 0 ∧ iteratedDeriv 2 f 0 = _
  constructor
  · refine (hf 0 h0).congr_deriv ?_
    simp [Q,Q',quad,hs.ne']
  · have he : deriv f =ᶠ[𝓝 0] fun t => Q' t / Q t / 2 := by
      filter_upwards [(hq 0).continuousAt.eventually_ne h0] with t ht
      exact (hf t ht).deriv
    rw [iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq,((hq'.fun_div (hq 0) h0).div_const 2).deriv]
    simp [Q,Q',quad]
    field_simp

end RowCalc

open RowCalc
variable {u : Row}

theorem sqLen_kick (hu : u ≠ 0) (a : Fin 3) (t : ℝ) :
    sqLen (kick u a t) = sqLen u * quad 1 (bloch u a) 1 t := by
  rw [length_poly,blochNum_eq_mul hu,quad]
  ring

theorem bloch_kick (hu : u ≠ 0) (a i : Fin 3) (t : ℝ) :
    bloch (kick u a t) i =
      quad (bloch u i) (rowNoise (bloch u) a i + bloch u a * bloch u i)
        ((if a = i then 2 * bloch u i else 0) - bloch u i) t /
      quad 1 (bloch u a) 1 t := by
  rw [bloch_eq_div,numerator_poly,sqLen_kick hu,linear_eq hu,blochNum_eq_mul hu]
  conv_rhs => rw [← mul_div_mul_left _ _ (sqLen_pos hu).ne']
  congr 1
  rw [quad]
  split <;> ring

theorem hasDerivAt_bloch_kick (hu : u ≠ 0) (a i : Fin 3) :
    HasDerivAt (fun t => bloch (kick u a t) i) (rowNoise (bloch u) a i) 0 := by
  simp_rw [bloch_kick hu]
  exact (ratio_derivatives _ _ _ _).1

theorem hasDerivAt_logLen_kick (hu : u ≠ 0) (a : Fin 3) :
    HasDerivAt (fun t => logLen (kick u a t)) (bloch u a / 2) 0 := by
  simp only [logLen,sqLen_kick hu]
  exact (log_derivatives (sqLen_pos hu) _).1

theorem iteratedDeriv_two_bloch_kick (hu : u ≠ 0) (a i : Fin 3) :
    iteratedDeriv 2 (fun t => bloch (kick u a t) i) 0 =
      (if a = i then 2 * bloch u i else 0) - bloch u i - bloch u i -
        2 * bloch u a * rowNoise (bloch u) a i := by
  simp_rw [bloch_kick hu]
  exact (ratio_derivatives _ _ _ _).2

theorem iteratedDeriv_two_logLen_kick (hu : u ≠ 0) (a : Fin 3) :
    iteratedDeriv 2 (fun t => logLen (kick u a t)) 0 = (1 - bloch u a ^ 2) / 2 := by
  simp only [logLen,sqLen_kick hu]
  exact (log_derivatives (sqLen_pos hu) _).2

theorem sum_iteratedDeriv_two_bloch_kick (hu : u ≠ 0) (i : Fin 3) :
    ∑ a, iteratedDeriv 2 (fun t => bloch (kick u a t) i) 0 = -4 * bloch u i := by
  simp only [iteratedDeriv_two_bloch_kick hu,Finset.sum_sub_distrib,mul_assoc,← Finset.mul_sum,
    rowNoise_contract (unit_bloch hu)]
  simp
  ring

theorem sum_iteratedDeriv_two_logLen_kick (hu : u ≠ 0) :
    ∑ a, iteratedDeriv 2 (fun t => logLen (kick u a t)) 0 = 1 := by
  have h := unit_bloch hu
  unfold unit at h
  simp only [iteratedDeriv_two_logLen_kick hu,Fin.sum_univ_three]
  linarith

end Hubbard.Sphere
