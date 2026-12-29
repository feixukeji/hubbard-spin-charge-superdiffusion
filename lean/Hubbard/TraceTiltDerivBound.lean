module

public import Hubbard.TraceGauge
public import Hubbard.TraceRank
public import Hubbard.TraceLpCurve

/-!
# Derivatives of the Gaussian weight and the axial rotation

The endpoint shift and the rotation have independent real speeds `a` and `b`.
For `|t| ≤ 1`, the derivative of their product is bounded by a deterministic
multiple of the matrix norm times a function of the endpoint alone.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem.Tilt
open TraceRank TraceLog

theorem norm_rot_le (t : ℝ) : ‖rot t‖ ≤ 1 := by
  rw [rot_diagonal, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  fin_cases i <;> simp [Complex.norm_exp]

theorem norm_trace_le (g : Mat) : ‖g.trace‖ ≤ 2 * ‖g‖ := by
  rw [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply, two_mul]
  exact (norm_add_le ..).trans (add_le_add (TraceTensor.norm_entry_le ..)
    (TraceTensor.norm_entry_le ..))

theorem traceLog_le (g : Mat) : ‖traceLog g‖ ≤ 2 * ‖g‖ := by
  have h := abs_H_sub_le g.trace 0
  rw [show H 0 = 0 by simp [H, argument], sub_zero, sub_zero] at h
  exact (Real.norm_eq_abs _).trans_le (h.trans (norm_trace_le g))

theorem rotation_le (g : Mat) : ‖rotation g‖ ≤ ‖g‖ := by
  rw [Real.norm_eq_abs, rotation]
  refine (abs_vel_le ..).trans ((norm_trace_le (g * Line.Insertion.e .z)).trans ?_)
  have h := norm_mul_le g (Line.Insertion.e .z)
  rw [CounterNorm.norm_basis] at h
  linarith only [h]

theorem traceLog_rot_deriv (g : Mat) (t : ℝ) :
    HasDerivAt (fun s => traceLog (g * rot s)) (rotation (g * rot t)) t := by
  have hr : HasDerivAt rot (rot t * Line.Insertion.e .z) t :=
    hasDerivAt_exp_smul_const (𝕂 := ℝ) (Line.Insertion.e .z) t
  have hg := hr.const_mul g
  rw [← mul_assoc] at hg
  let L := (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap
  have ht : HasDerivAt (fun s => Matrix.trace (g * rot s)) (tangent (g * rot t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hg
  exact hasDerivAt_H ht

def density (a u t : ℝ) := Real.exp ((a*t)*u - (a*t)^2/2)

def weight (a u t : ℝ) := (u-a*t) * density a u t

def weightDeriv (a u t : ℝ) := a * ((u-a*t)^2-1) * density a u t

theorem weight_deriv (a u t : ℝ) : HasDerivAt (weight a u) (weightDeriv a u t) t := by
  have hd := (hasDerivAt_id' t).const_mul a
  have he := ((hd.mul_const u).sub ((hd.pow 2).div_const 2)).exp
  refine ((hd.const_sub u).fun_mul he).congr_deriv ?_
  simp only [weightDeriv, density, Nat.cast_ofNat, Pi.sub_apply, Pi.pow_apply]
  ring

def integrand (a b u : ℝ) (g : Mat) (t : ℝ) :=
  weight a u t * traceLog (g * rot (b*t))

def slope (a b u : ℝ) (g : Mat) (t : ℝ) :=
  weightDeriv a u t * traceLog (g * rot (b*t)) +
    weight a u t * (rotation (g * rot (b*t)) * b)

theorem integrand_deriv (a b u : ℝ) (g : Mat) (t : ℝ) :
    HasDerivAt (integrand a b u g) (slope a b u g t) t := by
  have hb : HasDerivAt (fun s : ℝ => b*s) b t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul b
  exact (weight_deriv a u t).fun_mul ((traceLog_rot_deriv g (b*t)).comp t hb)

@[simp] theorem integrand_zero (a b u : ℝ) (g : Mat) :
    integrand a b u g 0 = u * traceLog g := by
  simp [integrand, weight, density]

theorem slope_zero (a b u : ℝ) (g : Mat) :
    slope a b u g 0 = a * ((u^2-1) * traceLog g) + b * (u * rotation g) := by
  simp [slope, weight, weightDeriv, density]
  ring

/-- A common bound for the shifted endpoint and its quadratic correction,
including the Gaussian change of density. -/
def envelope (a u : ℝ) := ((|u| + |a|)^2 + 1) * Real.exp (|a| * |u|)

theorem envelope_nonneg (a u : ℝ) : 0 ≤ envelope a u := by unfold envelope; positivity

theorem weight_bounds (a u t : ℝ) (ht : |t| ≤ 1) :
    ‖weight a u t‖ ≤ envelope a u ∧ ‖weightDeriv a u t‖ ≤ |a| * envelope a u := by
  have ha : |a*t| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) ht
  have hu : |u-a*t| ≤ |u| + |a| := (abs_sub _ _).trans (add_le_add le_rfl ha)
  have he : density a u t ≤ Real.exp (|a| * |u|) := by
    apply Real.exp_le_exp.mpr
    refine (sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))).trans ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  have hp : 0 < density a u t := Real.exp_pos _
  have h₁ : |u-a*t| ≤ (|u|+|a|)^2 + 1 :=
    hu.trans (by nlinarith [sq_nonneg (|u|+|a|-1)])
  have h₂ : |(u-a*t)^2-1| ≤ (|u|+|a|)^2 + 1 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_one, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hu _) le_rfl
  simp only [weight, weightDeriv, envelope, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  rw [← mul_assoc |a|]
  exact ⟨mul_le_mul h₁ he hp.le (by positivity),
    mul_le_mul (mul_le_mul_of_nonneg_left h₂ (abs_nonneg a)) he hp.le (by positivity)⟩

theorem slope_le (a b u : ℝ) (g : Mat) (t : ℝ) (ht : |t| ≤ 1) :
    ‖slope a b u g t‖ ≤ (2*|a| + |b|) * (envelope a u * ‖g‖) := by
  obtain ⟨h₁, h₂⟩ := weight_bounds a u t ht
  have hg : ‖g * rot (b*t)‖ ≤ ‖g‖ :=
    (norm_mul_le ..).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_rot_le _))
  have hlog := (traceLog_le _).trans (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2))
  have hrot := (rotation_le _).trans hg
  unfold slope
  refine (norm_add_le ..).trans ((add_le_add (norm_mul_le_of_le h₂ hlog)
    (norm_mul_le_of_le h₁ (norm_mul_le_of_le hrot (Real.norm_eq_abs b).le))).trans_eq ?_)
  ring

end Hubbard.TraceSystem.Tilt
