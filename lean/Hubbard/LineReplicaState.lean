module

public import Hubbard.ReplicaState
public import Hubbard.LineSandwichCore

/-!
# Comparing a candidate KMS functional with the finite Gibbs functional

Two copies with synchronized cuts produce an alternating sum over all
patterns. Its estimate is valid for every positive normalized matrix
functional, including restrictions of infinite-volume states. The only
observable norm on the right is the uncut half-time evolution.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Hubbard.Line

variable (p : Model) (n : ℕ) (f : Mat n →ₗ[ℂ] ℂ)

/-- The two replicas test the same cut Hamiltonian with different
observables. The partition function in both terms is the uncut one. -/
def cutDiscrepancy (A : Mat n) (S : Finset ℤ) : ℂ :=
  f (sandwich p n S A) * (W p n S).trace / (W p n (box n)).trace -
  f (sandwich p n S 1) * (W p n S * A).trace / (W p n (box n)).trace

theorem sandwich_uncut_mul (S : Finset ℤ) (A : Mat n) :
    sandwich p n (box n) A * (P p n * W p n S * P p n) = sandwich p n S A := by
  rw [sandwich, sandwich, ← mul_assoc, ← mul_assoc, mul_assoc _ (P p n) (P p n),
    mul_assoc (P p n * A) (W p n (box n)), ← mul_assoc (W p n (box n)), ← Q_mul_Q,
    mul_assoc (Q p n) (Q p n), Q_mul_P, mul_one, Q_mul_P, mul_one]

theorem trace_uncut_sandwich (S : Finset ℤ) (A : Mat n) :
    (W p n (box n) * sandwich p n S A).trace = (W p n S * A).trace := by
  rw [sandwich, ← mul_assoc, Matrix.trace_mul_cycle, ← mul_assoc _ (P p n * A),
    ← mul_assoc _ (P p n) A, P_mul_W_mul_P, one_mul, Matrix.trace_mul_comm]

/-- The indexing family may include gaps. All geometric information is
contained in the single-copy estimates. -/
theorem replica_sum_le (hf : ∀ X, X.PosSemidef → 0 ≤ f X) (h1 : f 1 = 1)
    (A : Mat n) (N : ℕ) (D : Finset ℕ → Finset ℤ) (h0 : D ∅ = box n)
    (he : Cut.Estimates (fun s => W p n (D s)) N (cutBound p)) :
    ‖∑ s ∈ (Finset.range N).powerset, (-(Cut.delta (2 * cutBound p ^ 2) : ℂ)) ^ s.card *
      cutDiscrepancy p n f A (D s)‖ ≤ rate p ^ N * (2 * ‖sandwich p n (box n) A‖) := by
  have h := he.replica_state_le (one_le_cutBound p) (P p n) (star_P p n)
    (by rw [h0, P_mul_W_mul_P]) f hf h1 (sandwich p n (box n) A)
  have hs (S : Finset ℤ) : P p n * W p n S * P p n = sandwich p n S 1 := by
    rw [sandwich, mul_one]
  simp only [h0, sandwich_uncut_mul] at h
  simp only [hs, trace_uncut_sandwich, mul_one] at h
  exact h

end Hubbard.Line

