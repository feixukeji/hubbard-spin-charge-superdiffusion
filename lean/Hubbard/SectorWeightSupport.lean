module

public import Hubbard.SectorWeightPositive
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Projection onto the nonzero spectrum of the Casimir

For a finite self-adjoint matrix K the support is the projection with
diagonal entries one at the nonzero eigenvalues and zero at zero. It
is characterized intrinsically by its action on K and the existence of
a partial inverse. These identities yield invariance under every algebra
automorphism fixing K.
-/

@[expose] public section
noncomputable section

open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Hubbard.Sector
open Fock Line Thermal

variable {L : ℕ} {K X : Chain.Space L}

def support (K : Chain.Space L) (hK : star K = K) : Chain.Space L :=
  let hk : K.IsHermitian := hK
  let Φ := Unitary.conjStarAlgAut ℂ (Chain.Space L) (star hk.eigenvectorUnitary)
  Φ.symm (Matrix.diagonal fun i => if hk.eigenvalues i = 0 then (0 : ℂ) else 1)

theorem support_self (hK : star K = K) : star (support K hK) = support K hK := by
  unfold support
  dsimp only
  rw [← map_star]
  congr 1
  ext a b
  by_cases he : a = b
  · subst b
    simp [Matrix.star_apply]
  · simp [Matrix.star_apply, he, Ne.symm he]

theorem support_right (hK : star K = K) : K * support K hK = K := by
  let hk : K.IsHermitian := hK
  let Φ := Unitary.conjStarAlgAut ℂ (Chain.Space L) (star hk.eigenvectorUnitary)
  have he : Φ K = Matrix.diagonal fun i => (hk.eigenvalues i : ℂ) :=
    hk.conjStarAlgAut_star_eigenvectorUnitary
  apply (show Function.Injective Φ from Φ.injective)
  rw [map_mul, he, show support K hK =
    Φ.symm (Matrix.diagonal fun i => if hk.eigenvalues i = 0 then (0 : ℂ) else 1) from rfl,
    Φ.apply_symm_apply, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases h : hk.eigenvalues i = 0 <;> simp [h]

theorem support_left (hK : star K = K) : support K hK * K = K := by
  simpa only [star_mul, support_self, hK] using congrArg star (support_right hK)

theorem support_inverse (hK : star K = K) :
    ∃ Q : Chain.Space L, K * Q = support K hK ∧ Q * K = support K hK := by
  let hk : K.IsHermitian := hK
  let Φ := Unitary.conjStarAlgAut ℂ (Chain.Space L) (star hk.eigenvectorUnitary)
  have he : Φ K = Matrix.diagonal fun i => (hk.eigenvalues i : ℂ) :=
    hk.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨Φ.symm (Matrix.diagonal fun i => (hk.eigenvalues i : ℂ)⁻¹), ?_, ?_⟩ <;>
    apply (show Function.Injective Φ from Φ.injective) <;>
    rw [map_mul, he, show support K hK =
      Φ.symm (Matrix.diagonal fun i => if hk.eigenvalues i = 0 then (0 : ℂ) else 1) from rfl,
      Φ.apply_symm_apply, Φ.apply_symm_apply, Matrix.diagonal_mul_diagonal] <;>
    congr 1 <;> funext i <;> by_cases h : hk.eigenvalues i = 0 <;> simp [h]

theorem support_sq (hK : star K = K) : support K hK * support K hK = support K hK := by
  obtain ⟨Q,hQ,_⟩ := support_inverse hK
  exact calc
    _ = support K hK * (K * Q) := by rw [hQ]
    _ = _ := by rw [← mul_assoc, support_left hK, hQ]

theorem support_comm (hK : star K = K) (h : Commute X K) :
    Commute X (support K hK) := by
  obtain ⟨Q,hQ,hQ'⟩ := support_inverse hK
  change X * support K hK = support K hK * X
  calc
    X * support K hK = X * (K * Q) := by rw [hQ]
    _ = support K hK * X * (K * Q) := by
      rw [← mul_assoc X, ← mul_assoc (support K hK * X), mul_assoc (support K hK) X, h.eq,
        ← mul_assoc (support K hK) K, support_left hK]
    _ = support K hK * X * support K hK := by rw [hQ]
    _ = Q * K * X * support K hK := by rw [hQ']
    _ = Q * K * X := by
      rw [mul_assoc Q K X, ← h.eq, mul_assoc Q, mul_assoc X, support_right hK]
    _ = support K hK * X := by rw [hQ']

theorem support_map (hK : star K = K) (Φ : Chain.Space L ≃⋆ₐ[ℂ] Chain.Space L)
    (h : Φ K = K) : Φ (support K hK) = support K hK := by
  obtain ⟨Q,hQ,_⟩ := support_inverse hK
  have hl : Φ (support K hK) * K = K := by
    simpa only [map_mul, h] using congrArg Φ (support_left hK)
  have hr : Φ (support K hK) = K * Φ Q := by rw [← hQ, map_mul, h]
  have he : Φ (support K hK) * support K hK = support K hK := by
    calc
      _ = Φ (support K hK) * (K * Q) := by rw [hQ]
      _ = _ := by rw [← mul_assoc, hl, hQ]
  have he' : support K hK * Φ (support K hK) = Φ (support K hK) := by
    rw [hr, ← mul_assoc, support_left hK]
  have hc := congrArg star he
  rw [star_mul, support_self, ← map_star, support_self, he'] at hc
  exact hc

theorem support_of_square_le (hK : star K = K) (h : star X * X ≤ K) :
    X * support K hK = X := by
  let R := 1 - support K hK
  have hz : K * R = 0 := by rw [show R = 1 - support K hK from rfl, mul_sub, mul_one, support_right, sub_self]
  have hh : star (X*R) * (X*R) ≤ 0 := by
    have he := star_left_conjugate_le_conjugate h R
    rw [mul_assoc (star R) K, hz, mul_zero] at he
    simpa only [star_mul, mul_assoc] using he
  have hv := le_antisymm hh (star_mul_self_nonneg _)
  have hx : X * R = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [← Matrix.star_eq_conjTranspose, hv, Matrix.trace_zero]
  rw [show R = 1 - support K hK from rfl, mul_sub, mul_one, sub_eq_zero] at hx
  exact hx.symm

end Hubbard.Sector
