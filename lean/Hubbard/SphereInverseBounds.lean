module

public import Hubbard.SphereIncrement
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Bounds for the length of a complex row after right multiplication

In dimension two the entries of the adjugate are signed entries of the
original matrix. Thus the same entrywise bound controls the action and,
when the determinant is one, its inverse.
-/

@[expose] public section
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.Sphere

private theorem vecMul_coord_le {g : AuxSplit.Mat ℂ} {R : ℝ}
    (h : ∀ i j, ‖g i j‖ ≤ R) (u : Row) (j : Fin 2) :
    ‖(u ᵥ* g) j‖ ≤ (‖u 0‖ + ‖u 1‖) * R := by
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two, add_mul]
  exact (norm_add_le ..).trans (add_le_add (norm_mul_le_of_le le_rfl (h 0 j))
    (norm_mul_le_of_le le_rfl (h 1 j)))

private theorem sqLen_of_entries {g : AuxSplit.Mat ℂ} {R : ℝ}
    (h : ∀ i j, ‖g i j‖ ≤ R) (u : Row) :
    sqLen (u ᵥ* g) ≤ 4 * sqLen u * R^2 := by
  have hc (j : Fin 2) : ‖(u ᵥ* g) j‖^2 ≤ 2 * sqLen u * R^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (vecMul_coord_le h u j) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right add_sq_le (sq_nonneg R)
  change ‖(u ᵥ* g) 0‖^2 + ‖(u ᵥ* g) 1‖^2 ≤ _
  linarith only [hc 0, hc 1]

theorem sqLen_vecMul_le (g : AuxSplit.Mat ℂ) (u : Row) :
    sqLen (u ᵥ* g) ≤ 4 * sqLen u * ‖g‖^2 :=
  sqLen_of_entries (TraceTensor.norm_entry_le g) u

theorem sqLen_le_sqLen_vecMul (g : AuxSplit.Mat ℂ) (u : Row) (hd : g.det = 1) :
    sqLen u ≤ 4 * sqLen (u ᵥ* g) * ‖g‖^2 := by
  have ha (i j : Fin 2) : ‖g.adjugate i j‖ ≤ ‖g‖ := by
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;>
      exact TraceTensor.norm_entry_le g _ _
  have h := sqLen_of_entries ha (u ᵥ* g)
  rwa [Matrix.vecMul_vecMul, Matrix.mul_adjugate, hd, one_smul, Matrix.vecMul_one] at h

theorem sqLen_vecMul_pos (g : AuxSplit.Mat ℂ) (u : Row) (hd : g.det = 1) (hu : u ≠ 0) :
    0 < sqLen (u ᵥ* g) := by
  have h := (sqLen_pos hu).trans_le (sqLen_le_sqLen_vecMul g u hd)
  exact pos_of_mul_pos_right (pos_of_mul_pos_left h (sq_nonneg _)) (by norm_num)

theorem inv_sqLen_vecMul_le (g : AuxSplit.Mat ℂ) (u : Row) (hd : g.det = 1) (hu : u ≠ 0) :
    (sqLen (u ᵥ* g))⁻¹ ≤ (4 / sqLen u) * ‖g‖^2 := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sqLen_pos hu),
    inv_mul_le_iff₀ (sqLen_vecMul_pos g u hd hu)]
  linarith only [sqLen_le_sqLen_vecMul g u hd]

end Hubbard.Sphere
