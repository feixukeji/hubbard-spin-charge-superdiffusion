module

public import Hubbard.AuxEndsBoundary

/-!
# Boundary derivatives of the physical open-chain auxiliary matrix

The four theorems `DT_zero`, `DT_one`, `DT_two`, `DT_three` give (ends)
through degree three. The Hamiltonian acts entry by entry; the products
on the right are ordered products of auxiliary matrices.
-/

@[expose] public section
noncomputable section

namespace Hubbard.AuxEnds
open AuxSplit AuxPhysical
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℂ A]

def matrixDeriv (K : A) : Mat A →ₗ[ℂ] Mat A where
  toFun X := Matrix.of fun a b => deriv K (X a b)
  map_add' X W := by
    apply Matrix.ext
    intro a b
    simp
  map_smul' r X := by
    apply Matrix.ext
    intro a b
    simp

theorem matrixDeriv_apply (K : A) (X : Mat A) (a b : Fin 2) :
    matrixDeriv K X a b = deriv K (X a b) := rfl

theorem matrixDeriv_mul (K : A) (X W : Mat A) :
    matrixDeriv K (X * W) = matrixDeriv K X * W + X * matrixDeriv K W := by
  apply Matrix.ext
  intro a b
  simp only [matrixDeriv_apply, Matrix.add_apply, Matrix.mul_apply, map_sum, deriv_mul,
    Finset.sum_add_distrib]

theorem matrixDeriv_aux (K : A) (X : Vec A) :
    matrixDeriv K (aux X) = aux (dv K X) := by
  apply Matrix.ext
  intro a b
  fin_cases a <;> fin_cases b <;> simp [matrixDeriv_apply, aux, twiceAux, dv]

theorem matrixDeriv_scalar (K X : A) :
    matrixDeriv K (scalar X) = scalar (deriv K X) := by
  apply Matrix.ext
  intro a b
  by_cases h : a = b <;> simp [matrixDeriv_apply, scalar, h]

variable [StarRing A] {L : ℕ} (c : Fin (L+1) → Spin → A)

/-- Open-chain derivative at zero field. -/
def D (U μ : ℝ) := matrixDeriv (H c U μ)

theorem D_apply (U μ : ℝ) (X : Mat A) (a b : Fin 2) :
    D c U μ X a b =
      Complex.I • ⁅hamiltonian c Finset.univ (Chain.openBonds (L+1)) U μ 0, X a b⁆ := rfl

/-- The physical interval matrix with the full open-chain bond set. -/
def openT (U : ℝ) := T (total c) (openY c U)

theorem DT_zero (U μ : ℝ) : D c U μ (openT c U 0) = 0 := by
  apply Matrix.ext
  intro a b
  by_cases h : a = b <;> simp [openT, T, D_apply, h, Ring.lie_def]

variable {c}

private lemma dv_total (hc : CAR c) (U μ : ℝ) : dv (H c U μ) (total c) = 0 :=
  funext (DM hc U μ)

private lemma dv_V (hc : CAR c) (U μ : ℝ) : dv (H c U μ) (V (total c)) = 0 := by
  funext a
  simp [dv, V, deriv_mul, DM hc]

private lemma deriv_dot (hc : CAR c) (U μ : ℝ) : deriv (H c U μ) (dot (total c) (total c)) = 0 := by
  simp [dot, deriv_mul, DM hc]

theorem DT_one (hc : CAR c) (U μ : ℝ) : D c U μ (openT c U 1) = 0 := by
  rw [openT, T, D, matrixDeriv_aux, dv_total hc, map_zero]

theorem DT_two (hc : CAR c) {U : ℝ} (hU : U ≠ 0) (μ : ℝ) :
    D c U μ (openT c U 2) = (U : ℂ)⁻¹ • (aux (S c 0) - aux (S c (Fin.last L))) := by
  rw [openT, T, expTwo, D]
  simp only [map_add, map_smul, matrixDeriv_mul, matrixDeriv_aux, dv_total hc, map_zero,
    zero_mul, mul_zero, add_zero, smul_zero, DY hc hU, map_sub]
  module

private theorem DT_three_raw (hc : CAR c) (U μ : ℝ) :
    D c U μ (openT c U 3) =
      (1/4 : ℂ) • aux (dv (H c U μ) (Z (openY c U))) +
      (1/4 : ℂ) • (aux (total c) * aux (dv (H c U μ) (openY c U)) +
        aux (dv (H c U μ) (openY c U)) * aux (total c)) := by
  rw [openT, T, expThree, logThree, D]
  simp only [map_add, map_smul, map_sub, matrixDeriv_mul, matrixDeriv_aux, matrixDeriv_scalar,
    dv_total hc, dv_V hc, deriv_dot hc, map_zero, zero_mul, mul_zero, add_zero, zero_add,
    sub_zero, smul_zero]

/-- Degree three of (ends), including the two ordered products with the
remaining spins and the signed endpoint contractions of the bond current. -/
theorem DT_three (hc : CAR c) {U : ℝ} (hU : U ≠ 0) (μ : ℝ) :
    D c U μ (openT c U 3) =
      (U : ℂ)⁻¹ • (aux (S c 0) ^ 2) - (U : ℂ)⁻¹ • (aux (S c (Fin.last L)) ^ 2) +
      (U : ℂ)⁻¹ • (aux (S c 0) * aux (total c - S c 0) -
        aux (total c - S c (Fin.last L)) * aux (S c (Fin.last L))) +
      (2 * Complex.I * (U : ℂ)^2)⁻¹ • aux (contacts c) := by
  rw [DT_three_raw hc, DZ hc hU, DY hc hU]
  simp only [map_add, map_sub, map_smul]
  rw [← comm_aux (separated_rest hc 0), ← comm_aux (separated_rest hc (Fin.last L)).symm]
  simp only [AuxSplit.comm, map_sub, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    pow_two, mul_inv_rev, div_eq_mul_inv]
  module

end Hubbard.AuxEnds
