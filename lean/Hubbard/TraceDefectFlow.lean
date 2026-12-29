module

public import Hubbard.TraceRankLog
public import Hubbard.TraceSolution
import Mathlib.Algebra.Order.Chebyshev

/-!
# Fourth moment of the flow in the auxiliary operator norm

At time `b` both spectral coefficient bounds hold with radius `2*√b`.
The four entries are estimated on the same probability space. Expansion
in matrix units and the fourth power inequality for a finite sum give
an explicit operator-norm bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceRank
open Sphere TraceBrownian TraceSystem TraceReplica

private theorem single_norm (i j : Fin 2) (z : ℂ) :
    ‖Matrix.single i j z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_single,
    Matrix.single_mul_single_same, ← Matrix.diagonal_single, Matrix.l2_opNorm_diagonal,
    Pi.norm_single, norm_mul, norm_star, sq]

private theorem matrix_four_le (A : Mat) :
    ‖A‖^4 ≤ 64 * ∑ ij : Fin 2 × Fin 2, ‖A ij.1 ij.2‖^4 := by
  have h : ‖A‖ ≤ ∑ ij : Fin 2 × Fin 2, ‖A ij.1 ij.2‖ := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single A]
    exact (norm_sum_le ..).trans (sum_le_sum fun i _ =>
      (norm_sum_le ..).trans (sum_le_sum fun j _ => (single_norm i j _).le))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 4).trans ?_
  have hp := pow_sum_le_card_mul_sum_pow (s := univ)
    (f := fun ij : Fin 2 × Fin 2 => ‖A ij.1 ij.2‖) (fun _ _ => norm_nonneg _) 3
  norm_num [Fintype.card_prod] at hp
  exact hp

private theorem flow_entry_four_le {b : ℝ} (hb : 1 ≤ b) (i j : Fin 2) :
    (∫ ω, ‖flow 1 b ω i j‖^4 ∂prob) ≤ Real.exp (288*b) := by
  have hb₀ := zero_lt_one.trans_le hb
  let z := TraceNodes.target (Real.sqrt b)
  have hz : ‖z‖ ≤ 2 * Real.sqrt b := TraceNodes.norm_target_le (Real.sqrt_pos.mpr hb₀)
  have hd : ‖spectralD z 0‖ ≤ (2 * Real.sqrt b)^2 := by
    rw [spectralD, norm_smul, norm_pow]
    exact (mul_le_of_le_one_right (sq_nonneg _)
      ((norm_driftBlock_le 0 (by norm_num)).trans (by norm_num))).trans
        (pow_le_pow_left₀ (norm_nonneg _) hz _)
  have hv (a : Fin 3) : ‖spectralV z a‖ ≤ 2 * Real.sqrt b := by
    rw [spectralV, norm_smul, CounterNorm.norm_basis]
    exact (mul_le_of_le_one_right (norm_nonneg _) (by norm_num)).trans hz
  rw [flow_eq 1 b hb₀.le, one_mul]
  refine (integral_norm_solution_pow_le (spectralD z 0) (spectralV z) i j 2
    (2 * Real.sqrt b) (by positivity) hd hv).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt hb₀.le]
  push_cast
  congr 1
  ring

private theorem integrable_entry_four (b : ℝ) (i j : Fin 2) :
    Integrable (fun ω => ‖flow 1 b ω i j‖^4) prob :=
  integrable_norm_solution_pow _ _ i j 2

theorem integrable_norm_flow_four (b : ℝ) :
    Integrable (fun ω => ‖flow 1 b ω‖^4) prob := by
  have hi := integrable_finsetSum (univ : Finset (Fin 2 × Fin 2))
    (fun ij _ => integrable_entry_four b ij.1 ij.2)
  have hm : Measurable (flow 1 b) := measurable_atTime _ _ _
  refine (hi.const_mul 64).mono' (hm.norm.pow_const 4).aestronglyMeasurable ?_
  exact ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖flow 1 b ω‖^4)]
    exact matrix_four_le _

/-- Fourth moment in the Hilbert space operator norm, with explicit
constants independent of the interval length. -/
theorem integral_norm_flow_four_le {b : ℝ} (hb : 1 ≤ b) :
    (∫ ω, ‖flow 1 b ω‖^4 ∂prob) ≤ 256 * Real.exp (288*b) := by
  have hi := integrable_finsetSum (univ : Finset (Fin 2 × Fin 2))
    (fun ij _ => integrable_entry_four b ij.1 ij.2)
  refine (integral_mono (integrable_norm_flow_four b) (hi.const_mul 64)
    (fun ω => matrix_four_le (flow 1 b ω))).trans ?_
  rw [integral_const_mul, integral_finsetSum _ (fun ij _ => integrable_entry_four b ij.1 ij.2)]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum fun ij _ => flow_entry_four_le hb ij.1 ij.2) (by norm_num : (0 : ℝ) ≤ 64)).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Hubbard.TraceRank
