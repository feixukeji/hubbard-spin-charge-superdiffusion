module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Positivity

/-!
# Constants and statements for one-dimensional exponential locality

The two estimates concern a single local insertion and interactions on an
arbitrary finite set of integer bonds. Their proofs are in `ExpLocality`.
There is no restriction on the size of the interaction bound `K`.
-/

@[expose] public section
noncomputable section

open NormedSpace
open scoped Matrix Matrix.Norms.L2Operator

namespace Hubbard.ExpLocality

/-- Dimension- and volume-independent constant. The large value reflects
a majorant evaluated at radius 8, leaving geometric decay at rate 1/4. -/
def bound (K : ℝ) : ℝ :=
  4 * (Real.exp (32 * K) * Real.exp (Real.exp (32 * K)))

theorem bound_pos (K : ℝ) : 0 < bound K := by
  unfold bound
  positivity

/-- The finite-dimensional form of the locality estimates. -/
structure Property (K B : ℝ) : Prop where
  pos : 0 < B
  norm_le : ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {c : ℤ} {h : ℤ → Matrix n n ℂ} {b X : Matrix n n ℂ}
    (S : Finset ℤ) (_hK : 0 ≤ K) (_hh : ∀ i, ‖h i‖ ≤ K)
    (_hc : ∀ i j, 1 < |i-j| → Commute (h i) (h j))
    (_hb : ‖b‖ ≤ K) (_hbc : ∀ i, 1 < |i-c| → Commute (h i) b)
    (_hX : ∀ i, 1 < |i-c| → Commute (h i) X),
    ‖exp ((∑ i ∈ S, h i) + b) * X * exp (-(∑ i ∈ S, h i))‖ ≤ B * ‖X‖
  sub_le : ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {c : ℤ} {h : ℤ → Matrix n n ℂ} {b X : Matrix n n ℂ}
    (S S' : Finset ℤ) (r : ℕ) (_hK : 0 ≤ K) (_hh : ∀ i, ‖h i‖ ≤ K)
    (_hc : ∀ i j, 1 < |i-j| → Commute (h i) (h j))
    (_hb : ‖b‖ ≤ K) (_hbc : ∀ i, 1 < |i-c| → Commute (h i) b)
    (_hX : ∀ i, 1 < |i-c| → Commute (h i) X)
    (_heq : ∀ i, |i-c| < (r : ℤ) → (i ∈ S ↔ i ∈ S')),
    ‖exp ((∑ i ∈ S, h i) + b) * X * exp (-(∑ i ∈ S, h i)) -
      exp ((∑ i ∈ S', h i) + b) * X * exp (-(∑ i ∈ S', h i))‖ ≤
      B * ‖X‖ * (1/4 : ℝ)^r

end Hubbard.ExpLocality
