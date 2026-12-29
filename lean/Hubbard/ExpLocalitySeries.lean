module

public import Hubbard.ExpLocalityCore
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Majorants for the perturbed commutator series

Writing the exponential of left and right multiplication as one power series
allows both a local perturbation of a Gibbs weight and the evolution of a local
observable. The scalar comparison theorem estimates each Taylor coefficient
separately, with a separate rate for the two possible extensions of a support.
-/

@[expose] public section
noncomputable section
open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.ExpLocality

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- This generator allows different perturbations on the two sides. -/
def generator (H b d : A) : A →L[ℝ] A :=
  ContinuousLinearMap.mul ℝ A (H + b) +
    (ContinuousLinearMap.mul ℝ A).flip (-(H + d))

theorem generator_apply (H b d X : A) :
    generator H b d X = (H + b) * X - X * (H + d) := by
  change (H + b) * X + X * -(H + d) = _
  rw [mul_neg, sub_eq_add_neg]

section Series
variable [CompleteSpace A]

private theorem exp_apply_hasSum (L : A →L[ℝ] A) (X : A) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • ((L ^ k) X)) (exp L X) := by
  let ev : (A →L[ℝ] A) →L[ℝ] A := ContinuousLinearMap.apply ℝ A X
  exact ((exp_series_hasSum_exp' (𝕂 := ℝ) L).map ev ev.continuous).congr_fun fun k => rfl

private theorem left_exp (P X : A) :
    exp (ContinuousLinearMap.mul ℝ A P) X = exp P * X := by
  have hp (k : ℕ) : (ContinuousLinearMap.mul ℝ A P ^ k) X = P ^ k * X := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, ContinuousLinearMap.mul_apply',
        ← mul_assoc, ← pow_succ']
  apply (exp_apply_hasSum _ X).unique
  apply ((exp_series_hasSum_exp' (𝕂 := ℝ) P).mul_right X).congr_fun
  intro k
  rw [hp, smul_mul_assoc]

private theorem right_exp (P X : A) :
    exp ((ContinuousLinearMap.mul ℝ A).flip P) X = X * exp P := by
  have hp (k : ℕ) : ((ContinuousLinearMap.mul ℝ A).flip P ^ k) X = X * P ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.mul_apply', mul_assoc, ← pow_succ]
  apply (exp_apply_hasSum _ X).unique
  apply ((exp_series_hasSum_exp' (𝕂 := ℝ) P).mul_left X).congr_fun
  intro k
  rw [hp, mul_smul_comm]

/-- Joint exponential series. Left and right multiplication commute even when
the underlying matrices do not. -/
theorem generator_hasSum (H b d X : A) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • ((generator H b d ^ k) X))
      (exp (H + b) * X * exp (-(H + d))) := by
  let L := ContinuousLinearMap.mul ℝ A (H + b)
  let R := (ContinuousLinearMap.mul ℝ A).flip (-(H + d))
  have hLR : Commute L R := by
    change L * R = R * L
    apply ContinuousLinearMap.ext
    intro Y
    exact (mul_assoc (H+b) Y (-(H+d))).symm
  have hsum := exp_apply_hasSum (generator H b d) X
  have he : exp (generator H b d) X = exp (H + b) * X * exp (-(H+d)) := by
    have he' : exp (L + R) = exp L * exp R := by
      apply exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hLR <;>
        rw [expSeries_radius_eq_top, Metric.eball_top_eq_univ] <;> trivial
    change exp (L + R) X = _
    rw [he', mul_apply_eq_comp]
    unfold L R
    rw [left_exp, right_exp, mul_assoc]
  rwa [he] at hsum

end Series

/-- Analytic upper envelope at radius `m`. The term `exp (a * t)` in the
exponent accounts for the boundary of the current interval. -/
def majorant (a : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  Real.exp (a * ((m : ℝ) + 1) * t) * Real.exp (Real.exp (a * t))

theorem majorant_pos (a : ℝ) (m : ℕ) (t : ℝ) : 0 < majorant a m t :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

theorem majorant_one_le {a t : ℝ} (m : ℕ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    1 ≤ majorant a m t :=
  one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
    (Real.one_le_exp (Real.exp_pos _).le)

theorem majorant_deriv (a : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (majorant a m)
      (majorant a m t * (a * ((m : ℝ)+1)) + majorant a (m+1) t * a) t := by
  have h₁ := ((hasDerivAt_id' t).const_mul (a * ((m : ℝ)+1))).exp
  have h₂ := ((hasDerivAt_id' t).const_mul a).exp.exp
  refine (h₁.mul h₂).congr_deriv ?_
  unfold majorant
  push_cast
  rw [show a * ((m:ℝ) + 1 + 1) * t = a * ((m:ℝ) + 1) * t + a*t by ring,
    Real.exp_add]
  ring

/-- Comparison for one term of the operator Taylor expansion. The hypothesis
is precisely the derivative bound supplied by the previous power. -/
theorem majorant_step (a : ℝ) (m k : ℕ) (M Y : ℝ) (hM : 0 ≤ M)
    (h : ∀ t : ℝ, 0 ≤ t → t ^ k / k.factorial * Y ≤
      (majorant a m t * (a * ((m : ℝ)+1)) + majorant a (m+1) t * a) * M)
    (t : ℝ) (ht : 0 ≤ t) :
    t ^ (k+1) / (k+1).factorial * Y ≤ majorant a m t * M := by
  let f (s : ℝ) := majorant a m s * M - s ^ (k+1) / (k+1).factorial * Y
  let f' (s : ℝ) := (majorant a m s * (a * ((m : ℝ)+1)) +
    majorant a (m+1) s * a) * M - s ^ k / k.factorial * Y
  have hd (s : ℝ) : HasDerivAt f (f' s) s := by
    have hp : HasDerivAt (fun x : ℝ => x ^ (k+1) / (k+1).factorial)
        (s ^ k / k.factorial) s := by
      refine ((hasDerivAt_pow (k+1) s).div_const _).congr_deriv ?_
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hne : ((k+1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    exact ((majorant_deriv a m s).mul_const M).sub (hp.mul_const Y)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
      (fun s _ => (hd s).hasDerivWithinAt)
      (fun s hs => sub_nonneg.mpr (h s (interior_subset hs)))
  have h₀ : 0 ≤ f 0 := by
    simp only [f, zero_pow (Nat.succ_ne_zero k), zero_div, zero_mul, sub_zero]
    exact mul_nonneg (majorant_pos _ _ _).le hM
  exact sub_nonneg.mp (h₀.trans (hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht))

end Hubbard.ExpLocality
