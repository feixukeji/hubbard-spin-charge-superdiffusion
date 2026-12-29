module

public import Hubbard.ThermalDynamics
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiable finite-matrix dynamics

The matrix norm used here is the finite-dimensional `L²` operator norm. Writing
the real-time exponentials as `exp (t • (±I • K))` lets Mathlib's exponential
derivative theorem apply directly over `ℝ`. The resulting derivative is then
identified with the complex-scaled form used by `Thermal.evolve`.
-/

@[expose] public section
noncomputable section
namespace Hubbard
namespace Thermal

open NormedSpace
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma real_smul_I (t : ℝ) (K : Matrix n n ℂ) :
    t • (Complex.I • K) = (Complex.I * (t : ℂ)) • K := by
  ext i j
  simp only [Matrix.smul_apply]
  rw [Algebra.smul_def, smul_eq_mul, smul_eq_mul]
  change (algebraMap ℝ ℂ) t * (Complex.I * K i j) =
    (Complex.I * (t : ℂ)) * K i j
  rw [show (algebraMap ℝ ℂ) t = (t : ℂ) by rfl]
  ring

private lemma real_smul_negI (t : ℝ) (K : Matrix n n ℂ) :
    t • (-Complex.I • K) = (-Complex.I * (t : ℂ)) • K := by
  ext i j
  simp only [Matrix.smul_apply]
  rw [Algebra.smul_def, smul_eq_mul, smul_eq_mul]
  change (algebraMap ℝ ℂ) t * (-Complex.I * K i j) =
    (-Complex.I * (t : ℂ)) * K i j
  rw [show (algebraMap ℝ ℂ) t = (t : ℂ) by rfl]
  ring

/-- A definitionally convenient real-scalar form of the matrix evolution. -/
def evolveR (t : ℝ) (K X : Matrix n n ℂ) :=
  NormedSpace.exp (t • (Complex.I • K)) * X *
    NormedSpace.exp (t • (-Complex.I • K))

lemma evolveR_eq_evolve (t : ℝ) (K X : Matrix n n ℂ) :
    evolveR t K X = evolve t K X := by
  unfold evolveR evolve
  rw [real_smul_I, real_smul_negI]

lemma hasDerivAt_evolveR (t : ℝ) (K X : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => evolveR s K X)
      ((NormedSpace.exp (t • (Complex.I • K)) * (Complex.I • K) * X) *
        NormedSpace.exp (t • (-Complex.I • K)) +
        (NormedSpace.exp (t • (Complex.I • K)) * X) *
          (NormedSpace.exp (t • (-Complex.I • K)) * (-Complex.I • K))) t := by
  unfold evolveR
  have hp := hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • K) t
  have hm := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Complex.I • K) t
  have hleft : HasDerivAt (fun s : ℝ =>
      NormedSpace.exp (s • (Complex.I • K)) * X)
      (NormedSpace.exp (t • (Complex.I • K)) * (Complex.I • K) * X) t :=
    hp.mul_const X
  exact hleft.mul (𝕜 := ℝ) hm

/-- The same derivative stated for the complex-scaled `Thermal.evolve`. -/
lemma hasDerivAt_evolve_real (t : ℝ) (K X : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => evolve s K X)
      ((NormedSpace.exp (t • (Complex.I • K)) * (Complex.I • K) * X) *
        NormedSpace.exp (t • (-Complex.I • K)) +
        (NormedSpace.exp (t • (Complex.I • K)) * X) *
          (NormedSpace.exp (t • (-Complex.I • K)) * (-Complex.I • K))) t := by
  have hf : (fun s : ℝ => evolveR s K X) = (fun s : ℝ => evolve s K X) :=
    funext fun s => evolveR_eq_evolve s K X
  exact hf ▸ hasDerivAt_evolveR t K X

end Thermal
end Hubbard
