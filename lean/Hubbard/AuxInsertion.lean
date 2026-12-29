module

public import Hubbard.AuxInsertionFormula

/-!
# Length and degree of the corrected physical insertion

At most two tiles occur, and each has length and degree at most three.
The same support bound holds after the endpoint corrections.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxInsertion
open AuxConvolution AuxSplit AuxRebuild AuxTile AuxEndpoint AuxEnds Finset

variable {R : Type*} [Ring R]

def Short (X : Series R) : Prop :=
  ∀ l r k, 3 < r-l ∨ 3 < k → X l r k = 0

theorem conv_zero {X Y : Series R} (hx : Short X) (hy : Short Y)
    {l r k : ℕ} (h : 6 < r-l ∨ 6 < k) (m : ℕ) : conv (X l m) (Y m r) k = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases hs : 3 < m-l ∨ 3 < i
  · rw [hx l m i hs, zero_mul]
  · rw [hy m r (k-i) (by omega), mul_zero]

theorem product_zero {X Y : Series R} (hx : Short X) (hy : Short Y)
    {l r k : ℕ} (h : 6 < r-l ∨ 6 < k) : (X ⋆ᵢ Y) l r k = 0 :=
  sum_eq_zero fun m _ => conv_zero hx hy h m

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {L l r k : ℕ}
  (c : Fin L → Spin → A) (U μ : ℝ)

theorem left_short : Short (left c U) := by
  intro l r k h
  by_cases hk : k ≤ 3
  · have h₁ : r ≠ l+1 := by omega
    have h₂ : r ≠ l+2 := by omega
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl|rfl|rfl|rfl <;>
      simp [left, h₁, h₂]
  · obtain ⟨i,rfl⟩ : ∃ i, k = i+4 := ⟨k-4, by omega⟩
    simp [left]

theorem right_short : Short (right c U) := by
  intro l r k h
  by_cases hk : k ≤ 3
  · have h₁ : r ≠ l+1 := by omega
    have h₂ : r ≠ l+2 := by omega
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl|rfl|rfl|rfl <;>
      simp [right, h₁, h₂]
  · obtain ⟨i,rfl⟩ : ∃ i, k = i+4 := ⟨k-4, by omega⟩
    simp [right]

variable {c}

theorem tile_short (hc : CAR c) (B : Finset ℕ) : Short (W' c U B) := by
  intro l r k h
  by_cases hk : k ≤ 3
  · exact W'_short U B hc (by omega)
  · simp [W', hk]

variable [StarModule ℂ A]

theorem insertion_zero (hc : CAR c) (hl : l ≤ r) (hr : r ≤ L) (h : 6 < r-l ∨ 6 < k) :
    (inverse c U (range L) ⋆ᵢ internal c U μ ⋆ᵢ inverse c U (range L)) l r k = 0 := by
  have ht := tile_short U hc (range L)
  rw [insertion U μ hc hl hr, ht l r k (by omega), map_zero, zero_add]
  exact sum_eq_zero fun m _ => by rw [conv_zero ht ht h, map_zero]

/-- The corrected insertion has length at most six and degree at most six.
This upper-support statement also holds for `U = 0`. -/
theorem residual_support (hc : CAR c) (hl : l ≤ r) (hr : r ≤ L) (h : 6 < r-l ∨ 6 < k) :
    AuxConvolution.residual c U μ l r k = 0 := by
  have ht := tile_short U hc (range L)
  have ha := left_short c U
  have hb := right_short c U
  rw [AuxConvolution.residual, corrected]
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [insertion_zero U μ hc hl hr h, ha l r k (by omega), hb l r k (by omega),
    product_zero ht ha h, product_zero hb ht h, sub_zero, sub_zero, add_zero, add_zero]

end Hubbard.AuxInsertion
