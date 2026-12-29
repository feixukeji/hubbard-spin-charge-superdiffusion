module

public import Hubbard.TraceSpectral
public import Hubbard.TraceUnitaryMoments

/-!
# Determinant of the spectral Euler step

The Pauli expansion gives an identity over the complex numbers. At
zero drift the random term is a real multiple of `z²`, so projecting
perpendicularly to this direction gives a lower bound independent of
the Gaussian increment.
-/

@[expose] public section
noncomputable section
open scoped ComplexConjugate
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica Line
open Insertion (e)

namespace DetMesh

private theorem det_pauli (a u v w : ℂ) :
    (a • (1 : AuxSplit.Mat ℂ) + u • e .x + v • e .y + w • e .z).det =
      a^2 + (u^2 + v^2 + w^2)/4 := by
  simp [Matrix.det_fin_two,e,Insertion.basis,AuxSplit.aux,AuxSplit.twiceAux]
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem step_pauli (z : ℂ) (ξ : ℝ) (N : ℕ) (y : Fin 3 → ℝ) :
    step (spectralD z ξ) (spectralV z) N y =
      (1 - 3*z^2/8 * (N:ℂ)⁻¹) • (1 : AuxSplit.Mat ℂ) +
      (z * (y 0:ℂ)) • e .x + (z * (y 1:ℂ)) • e .y +
      (z * (y 2:ℂ) + (N:ℂ)⁻¹ * z^2 * ξ) • e .z := by
  rw [spectralD,driftBlock,RingLocalGenerator.squares,Insertion.sum_axes]
  apply Matrix.ext
  intro i j
  simp only [RingLocalGenerator.basis_square,step,Matrix.of_apply,affine,spectralV,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_three,
    show axis 0 = .x from rfl,show axis 1 = .y from rfl,show axis 2 = .z from rfl]
  ring

def factor (z : ℂ) (ξ : ℝ) (N : ℕ) (y : Fin 3 → ℝ) : ℂ :=
  (1 - 3*z^2/8 * (N:ℂ)⁻¹)^2 + z^2/4 * (RealMesh.energy y:ℂ) +
    ((N:ℂ)⁻¹ * (z^3 * ξ / 2)) * (y 2:ℂ) + ((N:ℂ)⁻¹)^2 * (z^4 * (ξ:ℂ)^2/4)

theorem det_step (z : ℂ) (ξ : ℝ) (N : ℕ) (y : Fin 3 → ℝ) :
    (step (spectralD z ξ) (spectralV z) N y).det = factor z ξ N y := by
  rw [step_pauli,det_pauli,factor,RealMesh.energy,Fin.sum_univ_three]
  push_cast
  ring

theorem det_mesh (z : ℂ) (ξ : ℝ) (N : ℕ) (ω : Ω) :
    (mesh N z ξ ω).det = ∏ i, factor z ξ N (inc N i ω) := by
  let U := fun t : Fin N => step (spectralD z ξ) (spectralV z) N (inc N t ω)
  change Matrix.detMonoidHom (List.ofFn U).prod = _
  rw [map_list_prod,List.map_ofFn,List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => det_step z ξ N (inc N i ω)

end DetMesh

theorem det_step_zero (z : ℂ) (N : ℕ) (y : Fin 3 → ℝ) :
    (step (spectralD z 0) (spectralV z) N y).det =
      (1 - 3*z^2/8 * (N:ℂ)⁻¹)^2 + z^2/4 * (RealMesh.energy y:ℂ) := by
  simp [DetMesh.det_step,DetMesh.factor]

/-- A reverse triangle bound, valid for all complex spectral parameters. -/
theorem norm_det_step_zero_lower (z : ℂ) (N : ℕ) (y : Fin 3 → ℝ) :
    |‖1 - 3*z^2/8 * (N:ℂ)⁻¹‖^2 - ‖z‖^2/4 * RealMesh.energy y| ≤
      ‖(step (spectralD z 0) (spectralV z) N y).det‖ := by
  have hy : 0 ≤ RealMesh.energy y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [det_step_zero]
  have h := abs_norm_sub_norm_le ((1 - 3*z^2/8 * (N:ℂ)⁻¹)^2) (-(z^2/4 * (RealMesh.energy y:ℂ)))
  rw [sub_neg_eq_add,norm_neg,norm_pow,norm_mul,norm_div,norm_pow,Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy] at h
  exact h

/-- Projecting onto the normal to `z²` removes the noise entirely. -/
theorem norm_det_step_zero_phase (z : ℂ) (N : ℕ) (y : Fin 3 → ℝ) :
    |((1 - 3*z^2/8 * (N:ℂ)⁻¹)^2 * conj (z^2)).im| ≤
      ‖(step (spectralD z 0) (spectralV z) N y).det‖ * ‖z‖^2 := by
  rw [det_step_zero]
  have he : z^2/4 * (RealMesh.energy y:ℂ) * conj (z^2) =
      ((Complex.normSq (z^2) * RealMesh.energy y / 4 : ℝ) : ℂ) := by
    push_cast
    rw [← Complex.mul_conj]
    ring
  have h := Complex.abs_im_le_norm (((1 - 3*z^2/8 * (N:ℂ)⁻¹)^2 +
    z^2/4 * (RealMesh.energy y:ℂ)) * conj (z^2))
  rw [norm_mul,Complex.norm_conj,norm_pow (z:ℂ),add_mul,he,Complex.add_im,
    Complex.ofReal_im,add_zero] at h
  exact h

end Hubbard.TraceSystem
