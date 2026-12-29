module

public import Hubbard.FiniteDuhamel
public import Hubbard.CorrelationDynamics
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Imaginary-time integration by parts and the open-chain contact term -/

@[expose] public section
noncomputable section
open NormedSpace MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Hubbard
attribute [local instance 100] LieRing.ofAssociativeRing
namespace Thermal

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem imaginary_hasDerivAt (K X : Matrix n n ℂ) (u : ℝ) :
    HasDerivAt (fun v => imaginaryEvolve v K X)
      (imaginaryEvolve u K (-⁅K,X⁆)) u := by
  have hd := ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (-K) u).mul_const X).mul
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) K u)
  have he (t : ℝ) : (t:ℂ) • K = t • K := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  simp only [imaginaryEvolve,neg_smul,he,← smul_neg]
  refine hd.congr_deriv ?_
  rw [Ring.lie_def,neg_sub]
  simp only [mul_neg,neg_mul,mul_assoc,mul_add,add_mul,sub_eq_add_neg]
  exact add_comm _ _

theorem duhamel_derivative {β : ℝ} (hb : β ≠ 0) (K X Y : Matrix n n ℂ) :
    (β:ℂ) * duhamel β K (Complex.I • ⁅K,X⁆) Y = -Complex.I * gibbs β K ⁅X,Y⁆ := by
  let F := fun A u => gibbs β K (Y * imaginaryEvolve u K A)
  have hd (A : Matrix n n ℂ) (u : ℝ) :
      HasDerivAt (F A) (F (-⁅K,A⁆) u) u :=
    hasDerivAt_gibbs u ((imaginary_hasDerivAt K A u).const_mul Y) β K
  have hc (A : Matrix n n ℂ) : Continuous (F A) :=
    continuous_iff_continuousAt.mpr fun u => (hd A u).continuousAt
  have hi : (∫ u in (0:ℝ)..β, F (-⁅K,X⁆) u) = gibbs β K ⁅X,Y⁆ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd X u)
      ((hc _).intervalIntegrable _ _)]
    unfold F
    rw [duhamel_integrand_beta,duhamel_integrand_zero,Ring.lie_def]
    simp only [gibbs,mul_sub,Matrix.trace_sub,sub_div]
  have hs : F (Complex.I • ⁅K,X⁆) = fun u => -Complex.I * F (-⁅K,X⁆) u := by
    funext u
    simp only [F,imaginaryEvolve,gibbs,mul_neg,neg_mul,Matrix.trace_neg,neg_div,
      mul_smul_comm,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,mul_div_assoc,neg_neg]
  rw [duhamel,← mul_assoc,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hb),one_mul]
  change (∫ u in (0:ℝ)..β, F (Complex.I • ⁅K,X⁆) u) = _
  rw [hs,intervalIntegral.integral_const_mul,hi]

end Thermal

namespace Chain
open Thermal Fock

/-- The normalization in §6.1 for the total spin or charge current, including
the factors of one half in the density. No choice of Hamiltonian eigenbasis. -/
theorem currentDuhamel_contact (L : ℕ) (q : Channel) {β : ℝ} (hb : 0 < β) (U μ h : ℝ) :
    (β:ℂ) * currentDuhamel L q β U μ h =
      (1/4:ℂ) * gibbs β (H L U μ h) (∑ e ∈ openBonds L, bond annihilator e.1 e.2) := by
  have hi := duhamel_derivative hb.ne' (H L U μ h) (P L q) (J L q)
  rw [polar_derivative,contact] at hi
  rw [currentDuhamel,hi]
  simp only [gibbs,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,mul_div_assoc]
  rw [← mul_assoc,← mul_div_assoc (-Complex.I) Complex.I,neg_mul,Complex.I_mul_I,neg_neg]

end Chain
end Hubbard
