module

public import Hubbard.CARTraceCore
public import Hubbard.FiniteKMS
public import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.Ring

/-!
# Uniqueness of the finite-volume KMS functional

Cyclicity fixes the value of a matrix functional up to a scalar. Untwisting
the finite KMS relation with the inverse Boltzmann weight reduces it to this
trace identity. The functional need not be normalized or positive.
-/

@[expose] public section
noncomputable section

open NormedSpace
namespace Hubbard

variable {N : Type*} [Fintype N] [DecidableEq N]
  (f : Matrix N N ℂ →ₗ[ℂ] ℂ)

namespace CARTrace

theorem trace_scalar (hc : ∀ A B, f (A*B) = f (B*A)) (i : N) (X : Matrix N N ℂ) :
    f X = X.trace * f (Matrix.single i i 1) := by
  have h (j : N) : f (Matrix.single j j 1 * X) = X j j * f (Matrix.single i i 1) := by
    have he := hc (Matrix.single i j 1 * X) (Matrix.single j i 1)
    rw [Matrix.single_mul_mul_single, one_mul, mul_one, ← mul_assoc,
      Matrix.single_mul_single_same, one_mul] at he
    rw [← he]
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using
      f.map_smul (X j j) (Matrix.single i i 1)
  calc
    f X = f ((∑ j : N, Matrix.single j j 1) * X) := by rw [Matrix.sum_single_one, one_mul]
    _ = ∑ j, f (Matrix.single j j 1 * X) := by rw [Finset.sum_mul, map_sum]
    _ = ∑ j, X j j * f (Matrix.single i i 1) := Finset.sum_congr rfl fun j _ => h j
    _ = X.trace * f (Matrix.single i i 1) := by rw [← Finset.sum_mul]; rfl

theorem trace_unique [Nonempty N] (hc : ∀ A B, f (A*B) = f (B*A)) (X : Matrix N N ℂ) :
    f X = f 1 * tau X := by
  obtain ⟨i⟩ := ‹Nonempty N›
  rw [trace_scalar f hc i X, trace_scalar f hc i 1, tau, Matrix.trace_one]
  have h : (Fintype.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Cyclicity twisted by the inner automorphism with weight `W`. -/
theorem twisted_trace_unique [Nonempty N] {W V : Matrix N N ℂ}
    (hWV : W*V = 1) (hVW : V*W = 1) (hW : W.trace ≠ 0)
    (hf : ∀ A B, f (A*B) = f (B * (W * A * V))) (X : Matrix N N ℂ) :
    f X = f 1 * ((W*X).trace / W.trace) := by
  let g : Matrix N N ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y => f (Y*V)
      map_add' := fun A B => by rw [add_mul, map_add]
      map_smul' := fun z A => by rw [smul_mul_assoc, map_smul, RingHom.id_apply] }
  have hg : ∀ A B, g (A*B) = g (B*A) := by
    intro A B
    change f (A*B*V) = f (B*A*V)
    rw [mul_assoc, hf, ← mul_assoc, ← mul_assoc, mul_assoc B V W, hVW, mul_one]
  obtain ⟨i⟩ := ‹Nonempty N›
  have h (A : Matrix N N ℂ) : f A = (W*A).trace * g (Matrix.single i i 1) := by
    rw [Matrix.trace_mul_comm, ← trace_scalar g hg i (A*W)]
    change f A = f (A*W*V)
    rw [mul_assoc, hWV, mul_one]
  rw [h X, h 1, mul_one]
  field_simp

end CARTrace

namespace Thermal

/-- The finite KMS condition determines the entire matrix functional up
to its value on the identity. -/
theorem gibbs_kms_unique [Nonempty N] {β : ℝ} {K : Matrix N N ℂ} (hK : star K = K)
    (hf : ∀ A B, f (A*B) = f (B * imaginaryEvolve β K A)) (X : Matrix N N ℂ) :
    f X = f 1 * gibbs β K X :=
  CARTrace.twisted_trace_unique f (exp_neg_beta_inverse β K) (exp_beta_inverse β K)
    (partition_ne_zero hK β) hf X

end Thermal
end Hubbard
