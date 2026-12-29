module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The standard normal moments in the pairing recursion

Differentiating the Gaussian moment-generating function identifies the
limiting constants with integrals against the standard normal law.
-/

@[expose] public section
noncomputable section
open ProbabilityTheory MeasureTheory
namespace Hubbard.Line.Gaussian

def pairing : ℕ → ℕ
  | 0 => 1
  | m+1 => (2*m+1) * pairing m

def standardMoment (k : ℕ) : ℝ := ∫ x : ℝ, x^k ∂gaussianReal 0 1

theorem standardMoment_deriv (k : ℕ) :
    standardMoment k = iteratedDeriv k (fun t : ℝ => Real.exp (t^2/2)) 0 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1)
    (by simp) k
  simpa only [mgf_fun_id_gaussianReal,zero_mul,zero_add,NNReal.coe_one,one_mul,
    Pi.pow_apply,standardMoment] using h.symm

theorem standardMoment_rec (k : ℕ) :
    standardMoment (k+2) = ((k+1:ℕ):ℝ) * standardMoment k := by
  let f := fun t : ℝ => Real.exp (t^2/2)
  have hd : deriv f = (fun t : ℝ => t) * f := by
    ext t
    unfold f
    rw [_root_.deriv_exp (by fun_prop),Pi.mul_apply,deriv_div_const,
      deriv_fun_pow (by fun_prop),deriv_id'']
    norm_num
    ring
  rw [standardMoment_deriv,standardMoment_deriv,iteratedDeriv_succ',hd,
    iteratedDeriv_mul (by fun_prop) (by unfold f; fun_prop)]
  rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega))]
  · rw [Nat.choose_one_right,iteratedDeriv_fun_id_zero,ite_eq_left rfl,mul_one,Nat.add_sub_cancel]
  · intro i _ hi
    rw [iteratedDeriv_fun_id_zero,ite_eq_right hi,mul_zero,zero_mul]

theorem standardMoment_even (k : ℕ) : standardMoment (2*k) = (pairing k : ℝ) := by
  induction k with
  | zero => simp [pairing,standardMoment]
  | succ k ih =>
    rw [Nat.mul_succ,standardMoment_rec,ih,pairing,Nat.cast_mul]

theorem standardMoment_odd (k : ℕ) : standardMoment (2*k+1) = 0 := by
  induction k with
  | zero => simp [standardMoment]
  | succ k ih =>
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega,standardMoment_rec,ih,mul_zero]

end Hubbard.Line.Gaussian
