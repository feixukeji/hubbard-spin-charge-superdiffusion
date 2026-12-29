module

public import Hubbard.RingScalarRotation

/-!
# Joint physical and auxiliary spin

Twice the joint generator is `2 Mᵃ + σᵃ`. A covariant physical vector
contracted with the auxiliary Pauli matrices commutes with this generator.
The auxiliary part drops out under the trace since its entries are central.
-/

@[expose] public section
noncomputable section

namespace Hubbard.RingScalar
open AuxSplit AuxPhysical AuxEnds AuxHermitian
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℂ A] {P X W : Vec A}

def pauli (a : Fin 3) : Mat A := (2*Complex.I : ℂ) • aux (axis a)

def joint (P : Vec A) (a : Fin 3) := scalar ((2:ℂ) • P a) + pauli a

theorem scalar_left (x : A) (Y : Mat A) (i j : Fin 2) :
    (scalar x * Y) i j = x * Y i j := Matrix.diagonal_mul _ _ i j

theorem scalar_right (x : A) (Y : Mat A) (i j : Fin 2) :
    (Y * scalar x) i j = Y i j * x := Matrix.mul_diagonal _ _ i j

omit [Algebra ℂ A] in
private theorem axis_central (a b : Fin 3) (x : A) : Commute (axis a b) x := by
  unfold axis
  split
  · exact Commute.one_left x
  · exact Commute.zero_left x

private theorem aux_axis_central (a : Fin 3) (i j : Fin 2) (x : A) :
    Commute (aux (axis a) i j) x := by
  rw [aux,LinearMap.smul_apply,Matrix.smul_apply]
  apply Commute.smul_left
  have h (b) := axis_central a b x
  fin_cases i <;> fin_cases j
  · exact ((h 2).smul_left Complex.I).neg_left
  · exact (((h 0).smul_left Complex.I).neg_left).sub_left (h 1)
  · exact (((h 0).smul_left Complex.I).neg_left).add_left (h 1)
  · exact (h 2).smul_left Complex.I

theorem pauli_apart (a : Fin 3) (Y : Mat A) : Apart (pauli a) Y := by
  intro i j k l
  rw [pauli,Matrix.smul_apply]
  exact (aux_axis_central a i j (Y k l)).smul_left _

theorem pauli_scalar (a : Fin 3) (x : A) : Commute (pauli a) (scalar x) := by
  change pauli a * scalar x = scalar x * pauli a
  apply Matrix.ext
  intro i j
  rw [scalar_left,scalar_right,pauli,Matrix.smul_apply]
  exact ((aux_axis_central a i j x).smul_left _).eq

private theorem physical_deriv (K : A) (Y : Mat A) :
    matrixDeriv K Y = Complex.I • AuxSplit.comm (scalar K) Y := by
  apply Matrix.ext
  intro i j
  rw [matrixDeriv_apply,AuxEnds.deriv_apply,Ring.lie_def,AuxSplit.comm,Matrix.smul_apply,
    Matrix.sub_apply,scalar_left,scalar_right]

theorem joint_aux_of_dv {a : Fin 3} (h : dv (P a) X = cross (axis a) X) :
    Commute (joint P a) (aux X) := by
  have hsep : Separated (axis a) X := fun b d => axis_central a b (X d)
  have he : AuxSplit.comm (aux (axis a)) (aux X) =
      Complex.I • AuxSplit.comm (scalar (P a)) (aux X) := by
    rw [comm_aux hsep,← h,← matrixDeriv_aux,physical_deriv]
  rw [Commute,SemiconjBy,← sub_eq_zero,joint,add_mul,mul_add,add_sub_add_comm]
  simp only [pauli,map_smul,smul_mul_assoc,mul_smul_comm,← smul_sub]
  change (2:ℂ) • AuxSplit.comm (scalar (P a)) (aux X) +
    (2*Complex.I : ℂ) • AuxSplit.comm (aux (axis a)) (aux X) = 0
  rw [he,smul_smul,mul_assoc,Complex.I_mul_I,mul_neg_one,neg_smul,add_neg_cancel]

theorem joint_aux (h : Rotates P X) (a : Fin 3) : Commute (joint P a) (aux X) :=
  joint_aux_of_dv (rotated_dv h a)

theorem joint_dot (h : Rotates P X) (a : Fin 3) :
    Commute (joint P a) (scalar (dot X X)) := by
  have hc : Commute (P a) (dot X X) := by
    rw [commute_iff_lie_eq]
    exact (smul_eq_zero.mp (show Complex.I • ⁅P a,dot X X⁆ = 0 from dot_fixed h a)).resolve_left
      Complex.I_ne_zero
  exact ((hc.smul_left (2:ℂ)).map scalar).add_left (pauli_scalar _ _)

theorem joint_T (hX : Rotates P X) (hW : Rotates P W) (a : Fin 3) (k : ℕ) :
    Commute (joint P a) (T X W k) := by
  have hx := joint_aux hX a
  have hw := joint_aux hW a
  match k with
  | 0 => exact Commute.one_right _
  | 1 => exact hx
  | 2 => exact (hw.smul_right _).add_right ((hx.mul_right hx).smul_right _)
  | 3 =>
    have hz := joint_aux (rot_Z hW) a
    have hv := joint_aux_of_dv (V_dv hX a)
    have hl : Commute (joint P a) (logThree X W) :=
      ((hz.smul_right _).sub_right (hv.smul_right _)).sub_right ((joint_dot hX a).smul_right _)
    exact (hl.add_right (((hx.mul_right hw).add_right (hw.mul_right hx)).smul_right _)).add_right
      (((hx.mul_right hx).mul_right hx).smul_right _)
  | _ + 4 => exact Commute.zero_right _

theorem physical_trace {a : Fin 3} {Y : Mat A} (h : Commute (joint P a) Y) :
    Commute (P a) (Matrix.trace Y) := by
  have ht := congrArg Matrix.trace h.eq
  rw [joint,add_mul,mul_add,Matrix.trace_add,Matrix.trace_add,
    RingSeries.trace_cycle (pauli_apart a Y),add_left_inj] at ht
  simp only [Matrix.trace,Matrix.diag_apply,scalar_left,scalar_right,← Finset.mul_sum,
    ← Finset.sum_mul] at ht
  rw [smul_mul_assoc,mul_smul_comm] at ht
  exact smul_right_injective A (by norm_num : (2:ℂ) ≠ 0) ht

end Hubbard.RingScalar
