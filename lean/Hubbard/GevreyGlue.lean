module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# A global Gevrey-2 bound for the flat exponential

For g(x) = exp(-1/x) on the positive axis and zero elsewhere, set
Fₖ(x) = x⁻ᵏ g(x). The identity Fₖ' = Fₖ₊₂ − k Fₖ₊₁ includes the origin.
It gives a uniform real-variable estimate without a complex extension
of the cutoff.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Gevrey
open Polynomial

def flat (k : ℕ) (x : ℝ) := x⁻¹ ^ k * expNegInvGlue x

theorem flat_smooth (k : ℕ) : ContDiff ℝ ∞ (flat k) := by
  unfold flat
  simpa using expNegInvGlue.contDiff_polynomial_eval_inv_mul
    (n := ⊤) (X ^ k : Polynomial ℝ)

theorem flat_deriv (k : ℕ) :
    deriv (flat k) = flat (k+2) - (fun x => (k:ℝ) * flat (k+1) x) := by
  funext x
  have h := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X ^ k) x).deriv
  simp only [eval_pow, eval_X, derivative_X_pow, eval_mul, eval_sub, eval_C] at h
  unfold flat
  rw [h, Pi.sub_apply]
  cases k <;> simp only [Nat.succ_sub_one, Nat.cast_zero, zero_mul, pow_add, pow_one] <;> ring

theorem flat_le (k : ℕ) (x : ℝ) : |flat k x| ≤ (k.factorial : ℝ) := by
  by_cases h : x ≤ 0
  · simp [flat, expNegInvGlue.zero_of_nonpos h]
  have hx := lt_of_not_ge h
  have hp : 0 < (k.factorial : ℝ) := by positivity
  have h₀ : x⁻¹ ^ k ≤ Real.exp x⁻¹ * k.factorial :=
    (div_le_iff₀ hp).mp (Real.pow_div_factorial_le_exp _ (by positivity) _)
  rw [flat, expNegInvGlue, ite_eq_right h, Real.exp_neg, ← div_eq_mul_inv,
    abs_of_nonneg (by positivity), div_le_iff₀ (Real.exp_pos _), mul_comm (k.factorial : ℝ)]
  exact h₀

theorem flat_deriv_le (k n : ℕ) (x : ℝ) :
    |iteratedDeriv n (flat k) x| ≤ 2^n * ((k + 2*n).factorial : ℝ) := by
  induction n generalizing k with
  | zero => simpa using flat_le k x
  | succ n ih =>
    have hf (i : ℕ) : ContDiff ℝ n (flat i) := (flat_smooth i).of_le (by simp)
    have hg : ContDiff ℝ n (fun y => (k:ℝ) * flat (k+1) y) :=
      contDiff_const.mul (hf _)
    rw [iteratedDeriv_succ', flat_deriv, iteratedDeriv_sub (hf _).contDiffAt hg.contDiffAt,
      iteratedDeriv_const_mul_field]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (k:ℝ), abs_of_nonneg (show (0:ℝ) ≤ k by positivity)]
    refine (add_le_add (ih (k+2)) (mul_le_mul_of_nonneg_left (ih (k+1))
      (Nat.cast_nonneg k))).trans ?_
    rw [show k + 2 * (n+1) = k + 2 + 2*n by omega, pow_succ]
    have ha : (k:ℝ) * ((k+1+2*n).factorial : ℝ) ≤ ((k+2+2*n).factorial : ℝ) := by
      norm_cast
      rw [show k+2+2*n = (k+1+2*n)+1 by omega, Nat.factorial_succ]
      exact Nat.mul_le_mul_right _ (by omega)
    nlinarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ (2:ℝ)^n by positivity)]

theorem factorial_double (n : ℕ) :
    ((2*n).factorial : ℝ) ≤ 4^n * (n.factorial : ℝ)^2 := by
  norm_cast
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n - n = n by omega, mul_assoc, ← sq] at h
  rw [← h]
  exact Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans_eq
    (by rw [pow_mul]; norm_num))

theorem glue_le (n : ℕ) (x : ℝ) :
    |iteratedDeriv n expNegInvGlue x| ≤ 8^n * (n.factorial : ℝ)^2 := by
  have h := flat_deriv_le 0 n x
  rw [show flat 0 = expNegInvGlue by funext x; simp [flat], zero_add] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (factorial_double n)
    (show 0 ≤ (2:ℝ)^n by positivity)).trans_eq ?_)
  rw [← mul_assoc, ← mul_pow]
  norm_num

end Hubbard.Gevrey
