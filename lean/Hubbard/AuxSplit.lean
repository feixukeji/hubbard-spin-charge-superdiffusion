module

public import Hubbard.AuxSplitSpin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Factorization of the auxiliary matrix through order three

`T_split` is Lemma (split) for an arbitrary associative complex algebra.
The auxiliary space is two-dimensional; the two-by-two matrices have
entries in the physical algebra. No commutation of entries is implicit.
-/

@[expose] public section
noncomputable section

namespace Hubbard.AuxSplit
open Complex

abbrev Mat (A : Type*) := Matrix (Fin 2) (Fin 2) A

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Scalar on the auxiliary space, with the indicated physical coefficient. -/
abbrev scalar : A →ₐ[ℂ] Mat A := Matrix.scalarAlgHom (Fin 2) ℂ

/-- `-i σᵃ Xᵃ` in the usual Pauli basis. -/
def twiceAux : Vec A →ₗ[ℂ] Mat A where
  toFun X := !![-(I • X 2), -(I • X 0) - X 1; -(I • X 0) + X 1, I • X 2]
  map_add' X Y := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> module
  map_smul' c X := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> module

/-- `∑ a, eₐ Xᵃ`, with `eₐ = -i σᵃ / 2`. -/
def aux : Vec A →ₗ[ℂ] Mat A := (1/2 : ℂ) • twiceAux

private theorem twiceAux_mul (P Q : Vec A) :
    twiceAux P * twiceAux Q = -scalar (dot P Q) + twiceAux (cross P Q) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [twiceAux, scalar, Matrix.mul_apply, dot, Fin.sum_univ_three, cross, nextAxis,
      prevAxis, sub_mul, mul_sub, add_mul, mul_add, smul_smul, I_mul_I] <;>
    match_scalars <;> ring_nf <;> simp

/-- Multiplication table, also for noncommuting physical components. -/
theorem aux_mul (P Q : Vec A) :
    aux P * aux Q = (-1/4 : ℂ) • scalar (dot P Q) + (1/2 : ℂ) • aux (cross P Q) := by
  simp only [aux, LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, twiceAux_mul]
  module

variable {P Q Yp Yq : Vec A}

theorem comm_aux (h : Separated P Q) : comm (aux P) (aux Q) = aux (cross P Q) := by
  rw [comm, aux_mul, aux_mul, h.dot_flip, h.cross_flip, map_neg]
  module

/-- The nested commutator contains a scalar contribution `-i (P · Q) / 2`. -/
theorem double_comm_aux (h : Separated P Q) (hp : Rotates P P) :
    comm (aux P) (comm (aux P) (aux Q)) =
      aux (mixed P Q - squareTimes P Q) - (I/2) • scalar (dot P Q) := by
  rw [comm_aux h, comm, aux_mul, aux_mul]
  calc
    _ = (-1/4 : ℂ) • scalar (dot P (cross P Q) - dot (cross P Q) P) +
        (1/2 : ℂ) • aux (cross P (cross P Q) - cross (cross P Q) P) := by
          rw [map_sub, map_sub]
          module
    _ = _ := by
      rw [dot_cross_sub h hp, cross_cross_sub h, map_smul, map_smul]
      module

/-- The entire cubic coefficient in the exponent of (bch). -/
def logThree (M Y : Vec A) : Mat A :=
  (1/4 : ℂ) • aux (Z Y) - (1/12 : ℂ) • aux (V M) - (I/24) • scalar (dot M M)

set_option maxHeartbeats 1000000 in
theorem logThree_add (h : Separated P Q) (hl : Separated Yp Q) (hr : Separated P Yq)
    (hy : Separated Yp Yq) (hp : Rotates P P) (hq : Rotates Q Q)
    (hpy : Rotates P Yp) (hqy : Rotates Q Yq) :
    logThree (P + Q) (Yp + Yq + cross P Q) =
      logThree P Yp + logThree Q Yq +
      (1/4 : ℂ) • (comm (aux Yp) (aux Q) + comm (aux P) (aux Yq)) +
      (1/12 : ℂ) • (comm (aux P) (comm (aux P) (aux Q)) +
        comm (aux Q) (comm (aux Q) (aux P))) := by
  rw [double_comm_aux h hp, double_comm_aux h.symm hq, comm_aux hl, comm_aux hr, h.dot_flip]
  unfold logThree
  rw [Z_add h hl hr hy hp hq hpy hqy, V_add h, dot_add_self h]
  simp only [map_add, map_sub, map_smul]
  module

/-! ## Coefficients of `exp(z x + z² y / 2 + z³ w)` -/

def expTwo (x y : A) : A := (1/2 : ℂ) • y + (1/2 : ℂ) • (x * x)

def expThree (x y w : A) : A :=
  w + (1/4 : ℂ) • (x * y + y * x) + (1/6 : ℂ) • (x * x * x)

private theorem expTwo_add (p q u v : A) :
    expTwo (p + q) (u + v + comm p q) = expTwo q v + p * q + expTwo p u := by
  simp only [expTwo, comm, mul_add, add_mul]
  module

set_option maxHeartbeats 1000000 in
private theorem expThree_add (p q u v w t : A) :
    expThree (p + q) (u + v + comm p q)
      (w + t + (1/4 : ℂ) • (comm u q + comm p v) +
        (1/12 : ℂ) • (comm p (comm p q) + comm q (comm q p))) =
      expThree q v t + p * expTwo q v + expTwo p u * q + expThree p u w := by
  simp only [expThree, expTwo, comm, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, mul_assoc]
  module

/-- Coefficients of (bch) modulo `z⁴`, extended by zero above degree three. -/
def T (M Y : Vec A) : ℕ → Mat A
  | 0 => 1
  | 1 => aux M
  | 2 => expTwo (aux M) (aux Y)
  | 3 => expThree (aux M) (aux Y) (logThree M Y)
  | _ => 0

/-- Lemma (split): with the cut current omitted, the coefficient of degree `j ≤ 3`
is the convolution of the left and right interval matrices in this order. -/
theorem T_split (h : Separated P Q) (hl : Separated Yp Q) (hr : Separated P Yq)
    (hy : Separated Yp Yq) (hp : Rotates P P) (hq : Rotates Q Q)
    (hpy : Rotates P Yp) (hqy : Rotates Q Yq) (j : ℕ) (hj : j ≤ 3) :
    T (P + Q) (Yp + Yq + cross P Q) j =
      ∑ s ∈ Finset.range (j + 1), T P Yp s * T Q Yq (j - s) := by
  have cases_j : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases cases_j with rfl | rfl | rfl | rfl
  · simp [T]
  · simp [T, Finset.sum_range_succ, add_comm]
  · simp [T, Finset.sum_range_succ, ← comm_aux h, expTwo_add]
  · simp [T, Finset.sum_range_succ, ← comm_aux h, logThree_add h hl hr hy hp hq hpy hqy,
      -smul_add, -one_div, expThree_add]

end Hubbard.AuxSplit
