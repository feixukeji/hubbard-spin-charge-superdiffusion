module

public import Hubbard.ReplicaCore
public import Hubbard.CutPositivity

/-!
# Finite-volume clustering and comparison from local bond quotients

The one-cut identities are exact algebraic statements. The exponential rate
comes from positivity and locality of matrix quotients, independently of the
matrix dimensions, number of cuts and choice of observables.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
namespace Hubbard.Cut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {W : Finset ℕ → Matrix ι ι ℂ} {N : ℕ} {C : ℝ}

/-- Exponential clustering from the exact independence of the two sides of a cut. -/
theorem Estimates.cluster (h : Estimates W N C) (hC : 1 ≤ C) (X Y : Matrix ι ι ℂ)
    (hf : ∀ S, S ⊆ Finset.range N → S.Nonempty →
      (W S * (X * Y)).trace * (W S).trace = (W S * X).trace * (W S * Y).trace) :
    ‖(W ∅ * (X * Y)).trace / (W ∅).trace -
      ((W ∅ * X).trace / (W ∅).trace) * ((W ∅ * Y).trace / (W ∅).trace)‖ ≤
      rho (2 * C ^ 2) ^ N * (2 * ‖X‖ * ‖Y‖) :=
  cluster_of_decay ((h.replicate_estimates h).decay (replica_constant hC)) hC X Y hf

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
variable {V : Finset ℕ → Matrix κ κ ℂ}

/-- The effect of changing one side of a box decreases exponentially in the
number of intervening cuts, even when the two Hilbert spaces differ. -/
theorem Estimates.compare (h : Estimates W N C) (h' : Estimates V N C) (hC : 1 ≤ C)
    (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ)
    (hf : ∀ S, S ⊆ Finset.range N → S.Nonempty →
      (W S * X).trace / (W S).trace = (V S * Y).trace / (V S).trace) :
    ‖(W ∅ * X).trace / (W ∅).trace - (V ∅ * Y).trace / (V ∅).trace‖ ≤
      rho (2 * C ^ 2) ^ N * (‖X‖ + ‖Y‖) :=
  compare_of_decay ((h.replicate_estimates h').decay (replica_constant hC))
    hC h.pos h'.pos X Y hf

end Hubbard.Cut
