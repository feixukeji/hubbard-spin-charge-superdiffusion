module

public import Hubbard.RingScalarAux

/-!
# Hermitian tiles and the real Pauli axes

On axes zero and two, twice the spin and the auxiliary Pauli matrix
are expressed with integer coefficients. This allows reflection to be
handled using only the involution of the physical ring. The remaining
axis follows from the spin commutator after taking the trace.
-/

@[expose] public section
noncomputable section

namespace Hubbard.RingScalar
open AuxSplit AuxPhysical AuxHermitian

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
  {L : ℕ} {P : Vec A} {a : Fin 3} {X : Mat A}

omit [StarRing A] in
private theorem pauli_eq (a : Fin 3) :
    pauli (A := A) a = Complex.I • twiceAux (axis a) := by
  rw [pauli,aux,LinearMap.smul_apply,smul_smul,
    show (2*Complex.I : ℂ) * (1/2) = Complex.I by ring]

theorem reflect_pauli (ha : a ≠ 1) : reflect (pauli (A := A) a) = -pauli a := by
  rw [pauli_eq]
  apply Matrix.ext
  intro i j
  fin_cases a
  · fin_cases i <;> fin_cases j <;> simp [reflect,twiceAux,axis,smul_smul]
  · exact (ha rfl).elim
  · fin_cases i <;> fin_cases j <;> simp [reflect,twiceAux,axis,smul_smul]

private theorem twice_spin_self (c : Fin L → Spin → A) (x : Fin L) (ha : a ≠ 1) :
    star ((2:ℂ) • S c x a) = (2:ℂ) • S c x a := by
  fin_cases a
  · simp [S,bilinear,Yangian.E,smul_smul,add_comm]
  · exact (ha rfl).elim
  · simp [S,bilinear,Yangian.E,smul_smul]

theorem twice_total_self (c : Fin L → Spin → A) (ha : a ≠ 1) :
    star ((2:ℂ) • M c Finset.univ a) = (2:ℂ) • M c Finset.univ a := by
  simp only [M,Finset.sum_apply,Finset.smul_sum,star_sum,twice_spin_self c _ ha]

private theorem reflect_left (x : A) (Y : Mat A) :
    reflect (scalar x * Y) = reflect Y * scalar (star x) := by
  apply Matrix.ext
  intro i j
  rw [scalar_right]
  fin_cases i <;> fin_cases j <;> simp [reflect]

private theorem reflect_right (x : A) (Y : Mat A) :
    reflect (Y * scalar x) = scalar (star x) * reflect Y := by
  apply Matrix.ext
  intro i j
  rw [scalar_left]
  fin_cases i <;> fin_cases j <;> simp [reflect]

theorem joint_reflect (ha : a ≠ 1) (hp : star ((2:ℂ) • P a) = (2:ℂ) • P a)
    (h : Commute (joint P a) X) : Commute (joint P a) (reflect X) := by
  have hd : Apart X (pauli a) := fun i j k l => (pauli_apart a X k l i j).symm
  have he := congrArg reflect h.eq
  rw [joint,add_mul,mul_add,reflect_add,reflect_add,reflect_left,reflect_right,hp,
    reflect_mul (pauli_apart a X),reflect_mul hd,reflect_pauli ha,neg_mul,mul_neg,
    ← sub_eq_add_neg,← sub_eq_add_neg,sub_eq_sub_iff_add_eq_add] at he
  rw [Commute,SemiconjBy,joint,add_mul,mul_add]
  exact he.symm

theorem joint_herm (ha : a ≠ 1) (hp : star ((2:ℂ) • P a) = (2:ℂ) • P a)
    (h : Commute (joint P a) X) : Commute (joint P a) (herm X) :=
  (h.add_right (joint_reflect ha hp h)).smul_right (1/2:ℂ)

end Hubbard.RingScalar
