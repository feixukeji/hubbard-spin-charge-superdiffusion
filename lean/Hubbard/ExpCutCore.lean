module

public import Hubbard.ExpLocalityCore
import Mathlib.Tactic.NormNum

/-!
# Exponential weights obtained by removing interaction terms
-/

@[expose] public section
noncomputable section

open NormedSpace

namespace Hubbard.ExpLocality

/-- Delete the terms indexed by `D`, using `a` as the origin. -/
def cutSet (S : Finset ℤ) (a : ℤ) (D : Finset ℕ) : Finset ℤ :=
  S \ D.image (fun i : ℕ => a + (i : ℤ))

/-- Unnormalised Gibbs matrix after deleting the designated interactions.
The sign and inverse temperature are included in `h`. -/
def cutWeight {n : Type*} [Fintype n] [DecidableEq n]
    (h : ℤ → Matrix n n ℂ) (S : Finset ℤ) (a : ℤ) (D : Finset ℕ) : Matrix n n ℂ :=
  exp (∑ i ∈ cutSet S a D, h i)

@[simp] theorem cutSet_empty (S : Finset ℤ) (a : ℤ) : cutSet S a ∅ = S := by
  simp [cutSet]

theorem mem_cutSet {S : Finset ℤ} {a j : ℤ} {D : Finset ℕ} :
    j ∈ cutSet S a D ↔ j ∈ S ∧ ∀ i ∈ D, a + (i : ℤ) ≠ j := by
  simp [cutSet, Finset.mem_sdiff, Finset.mem_image]

theorem cutSet_insert (S : Finset ℤ) (a : ℤ) (D : Finset ℕ) (c : ℕ) :
    cutSet S a (insert c D) = (cutSet S a D).erase (a + (c : ℤ)) := by
  ext i
  simp only [cutSet, Finset.image_insert, Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
  exact and_left_comm

theorem one_le_bound (K : ℝ) (hK : 0 ≤ K) : 1 ≤ bound K := by
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity))
      (Real.one_le_exp (Real.exp_pos _).le))

end Hubbard.ExpLocality
