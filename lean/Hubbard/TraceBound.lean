module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional

/-!
# Operator norm bounds for arbitrary finite Gibbs weights

Positivity makes the norm of the weighted trace equal to its value at the
identity. In particular the bounds do not depend on the dimension of a box.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Matrix
namespace Hubbard
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Matrix ι ι ℂ}

/-- Positivity of the weighted trace does not require the factors to commute. -/
lemma trace_mul_nonneg_of_posSemidef {X : Matrix ι ι ℂ}
    (hW : W.PosSemidef) (hX : X.PosSemidef) : 0 ≤ (W * X).trace := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hW.nonneg
  rw [Matrix.star_eq_conjTranspose, ← Matrix.trace_mul_cycle B X Bᴴ]
  exact (hX.mul_mul_conjTranspose_same B).trace_nonneg

lemma norm_trace_mul_le_of_posSemidef (hW : W.PosSemidef) (X : Matrix ι ι ℂ) :
    ‖(W * X).trace‖ ≤ W.trace.re * ‖X‖ := by
  let f : Matrix ι ι ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mul ℂ _ W))
  have hmono : Monotone f := by
    rw [monotone_iff_map_nonneg]
    intro Y hY
    exact trace_mul_nonneg_of_posSemidef hW (Matrix.nonneg_iff_posSemidef.mp hY)
  have hnorm : (‖f‖ : ℂ) = (W * 1).trace :=
    ContinuousLinearMap.monotone_iff_opNorm_eq_map_one.mp hmono
  have he : ‖f‖ = W.trace.re := by simpa using congrArg Complex.re hnorm
  rw [← he]
  exact f.le_opNorm X

lemma norm_trace_mul_le (hW : W.PosDef) (X : Matrix ι ι ℂ) :
    ‖(W * X).trace‖ ≤ W.trace.re * ‖X‖ :=
  norm_trace_mul_le_of_posSemidef hW.posSemidef X

lemma norm_trace_div_le (hW : W.PosDef) (X : Matrix ι ι ℂ) :
    ‖(W * X).trace / W.trace‖ ≤ ‖X‖ := by
  by_cases hz : W.trace = 0
  · simp [hz]
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz), mul_comm]
  exact (norm_trace_mul_le hW X).trans
    (mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (norm_nonneg _))

end Hubbard
