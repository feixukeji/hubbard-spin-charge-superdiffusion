module

public import Hubbard.TraceSpectral
public import Hubbard.TraceSolution

/-!
# The scalar norm factor of a real spectral Euler product

The three skew-adjoint noise matrices form the Pauli basis. A real
linear combination squares to a scalar, so each Euler step multiplies
the Gram matrix by a scalar. The product identity holds pathwise.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica Line

namespace RealMesh

def energy (y : Fin 3 → ℝ) : ℝ := ∑ a, y a ^ 2

def factor (x : ℝ) (N : ℕ) (y : Fin 3 → ℝ) : ℝ :=
  (1 - 3*x^2/8 * (N:ℝ)⁻¹)^2 + x^2/4 * energy y

def total (x : ℝ) (N : ℕ) (ω : Ω) : ℝ := ∏ i, factor x N (inc N i ω)

def rotation (y : Fin 3 → ℝ) : AuxSplit.Mat ℂ :=
  ∑ a, (y a : ℂ) • Insertion.e (axis a)

theorem star_rotation (y : Fin 3 → ℝ) : star (rotation y) = -rotation y := by
  simp only [rotation, star_sum, star_smul, CounterNorm.star_basis, Complex.star_def,
    Complex.conj_ofReal, smul_neg, Finset.sum_neg_distrib]

theorem rotation_sq (y : Fin 3 → ℝ) :
    rotation y * rotation y = (-(energy y : ℂ)/4) • (1 : AuxSplit.Mat ℂ) := by
  let p : AuxSplit.Vec ℂ := fun a => y a
  have he : rotation y = AuxSplit.aux p := by
    unfold rotation Insertion.e
    simp_rw [← map_smul, ← map_sum]
    apply congrArg AuxSplit.aux
    funext i
    fin_cases i <;> simp [axis, p, Fin.sum_univ_three, Insertion.basis]
  have hc : AuxSplit.cross p p = 0 := by
    funext i
    simp only [AuxSplit.cross, Pi.zero_apply]
    exact sub_eq_zero.mpr (mul_comm _ _)
  have hd : AuxSplit.dot p p = (energy y : ℂ) := by
    simp [AuxSplit.dot, p, energy, sq]
  have hs (z : ℂ) : AuxSplit.scalar z = z • (1 : AuxSplit.Mat ℂ) := by
    simpa only [smul_eq_mul, mul_one, map_one] using map_smul AuxSplit.scalar z (1:ℂ)
  rw [he, AuxSplit.aux_mul, hc, map_zero, smul_zero, add_zero, hd, hs, smul_smul]
  congr 1
  ring

theorem drift_real (x : ℝ) :
    spectralD (x:ℂ) 0 = (-3*(x:ℂ)^2/8) • (1 : AuxSplit.Mat ℂ) := by
  rw [spectralD, driftBlock, Complex.ofReal_zero, zero_smul, add_zero,
    RingLocalGenerator.squares, Insertion.sum_axes]
  simp only [RingLocalGenerator.basis_square, ← add_smul, smul_smul]
  congr 1
  ring

theorem step_real (x : ℝ) (N : ℕ) (y : Fin 3 → ℝ) :
    step (spectralD (x:ℂ) 0) (spectralV x) N y =
      ((1 - 3*x^2/8 * (N:ℝ)⁻¹ : ℝ) : ℂ) • (1 : AuxSplit.Mat ℂ) +
        (x:ℂ) • rotation y := by
  rw [drift_real]
  ext i j
  simp only [step, Matrix.of_apply, affine, spectralV, rotation,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  push_cast
  ring

theorem star_step_mul (x : ℝ) (N : ℕ) (y : Fin 3 → ℝ) :
    let U := step (spectralD (x:ℂ) 0) (spectralV x) N y
    star U * U = (factor x N y : ℂ) • (1 : AuxSplit.Mat ℂ) := by
  let a := 1 - 3*x^2/8 * (N:ℝ)⁻¹
  let B := (x:ℂ) • rotation y
  have hB : star B = -B := by
    rw [show B = (x:ℂ) • rotation y from rfl, star_smul, star_rotation,
      Complex.star_def, Complex.conj_ofReal, smul_neg]
  have hsq : B * B = -(((x^2/4 * energy y : ℝ) : ℂ) • (1 : AuxSplit.Mat ℂ)) := by
    unfold B
    rw [smul_mul_assoc, mul_smul_comm, rotation_sq, smul_smul, smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring
  dsimp only
  rw [step_real]
  change star ((a:ℂ) • (1 : AuxSplit.Mat ℂ) + B) * ((a:ℂ) • 1 + B) =
    ((a^2 + x^2/4 * energy y : ℝ) : ℂ) • 1
  rw [star_add, star_smul, star_one, Complex.star_def, Complex.conj_ofReal, hB,
    add_mul, mul_add, mul_add, neg_mul, neg_mul, hsq, neg_neg, smul_mul_assoc,
    one_mul, smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul,
    Complex.ofReal_add, Complex.ofReal_pow, sq (a:ℂ), add_smul]
  abel

private theorem star_prod_mul (x : ℝ) (N : ℕ) {m : ℕ} (y : Fin m → Fin 3 → ℝ) :
    let A := (List.ofFn fun i => step (spectralD (x:ℂ) 0) (spectralV x) N (y i)).prod
    star A * A = (↑(∏ i, factor x N (y i)) : ℂ) • (1 : AuxSplit.Mat ℂ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    dsimp only
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, Complex.ofReal_mul, star_mul,
      mul_assoc, ← mul_assoc (star (step _ _ _ _)), star_step_mul, smul_mul_assoc,
      one_mul, mul_smul_comm, ih (fun i => y i.succ), smul_smul]

theorem star_mesh_mul (x : ℝ) (N : ℕ) (ω : Ω) :
    star (mesh N (x:ℂ) 0 ω) * mesh N (x:ℂ) 0 ω =
      (total x N ω : ℂ) • (1 : AuxSplit.Mat ℂ) :=
  star_prod_mul x N (fun i => inc N i ω)

end RealMesh
end Hubbard.TraceSystem
