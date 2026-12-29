module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Cutting bonds in a family of matrix weights

The cut sets index different Hamiltonians.  No commutativity or distance bound on
the weights themselves is assumed.  The locality estimate tests one additional
cut to the left of the bond under consideration.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder Matrix Matrix.Norms.L2Operator
namespace Hubbard.Cut

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Right quotient of the unnormalised weights before and after a cut. -/
def ratio (W : Finset ℕ → Matrix ι ι ℂ) (S : Finset ℕ) (c : ℕ) : Matrix ι ι ℂ :=
  W (insert c S) * (W S)⁻¹

/-- Successively subtract the contribution with the next bond removed. -/
def residual (δ : ℝ) (W : Finset ℕ → Matrix ι ι ℂ) : ℕ → Finset ℕ → Matrix ι ι ℂ
  | 0, S => W S
  | n+1, S => residual δ W n S - (δ : ℂ) • residual δ W n (insert n S)

/-- Finite, checkable bounds on one-bond changes of the matrix weight. -/
structure Estimates (W : Finset ℕ → Matrix ι ι ℂ) (N : ℕ) (C : ℝ) : Prop where
  pos : ∀ S, S ⊆ Finset.range N → (W S).PosDef
  bound : ∀ S, S ⊆ Finset.range N → ∀ c, c < N → ‖ratio W S c‖ ≤ C
  rev : ∀ S, S ⊆ Finset.range N → ∀ c, c < N → ‖W S * (W (insert c S))⁻¹‖ ≤ C
  locality : ∀ S, S ⊆ Finset.range N → ∀ c, c < N → ∀ n, n < c →
    ‖ratio W S c - ratio W (insert n S) c‖ ≤ C * (1/4 : ℝ) ^ (c-n)

/-- A volume-independent coefficient for subtracting the cut weight. -/
def delta (C : ℝ) : ℝ := 1 / (16 * C ^ 3)

/-- Uniform factor in the upper bound on the trace per step. -/
def rho (C : ℝ) : ℝ := 1 - delta C / (2*C)

variable {C : ℝ}

lemma delta_pos (hC : 1 ≤ C) : 0 < delta C := by
  have : 0 < C := by linarith
  unfold delta
  positivity

lemma delta_mul_le (hC : 1 ≤ C) : delta C * (2*C) ≤ 1/8 := by
  have : 0 < C := by linarith
  unfold delta
  field_simp
  nlinarith

lemma rho_pos (hC : 1 ≤ C) : 0 < rho C := by
  have : 0 < C := by linarith
  have hd := delta_pos hC
  have hδ : delta C ≤ 1/8 :=
    (le_mul_of_one_le_right hd.le (show 1 ≤ 2*C by linarith)).trans (delta_mul_le hC)
  unfold rho
  rw [sub_pos, div_lt_iff₀ (by positivity : 0 < 2*C)]
  linarith

lemma rho_lt_one (hC : 1 ≤ C) : rho C < 1 := by
  have : 0 < C := by linarith
  have hd := delta_pos hC
  exact sub_lt_self _ (by positivity : 0 < delta C / (2*C))

/-- Statement available to clients that factor the recursion from its application. -/
def Decay (W : Finset ℕ → Matrix ι ι ℂ) (N : ℕ) (C : ℝ) : Prop :=
  (residual (delta C) W N ∅).PosDef ∧
    (residual (delta C) W N ∅).trace.re ≤ (rho C)^N * (W ∅).trace.re

end Hubbard.Cut
