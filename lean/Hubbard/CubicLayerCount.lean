module

public import Hubbard.CubicLayers
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Int.Interval

/-!
# Counting offsets in a dyadic layer, uniformly under real shifts

One site is fixed at an arbitrary real coordinate. The other two run
on independent shifts of the integer lattice. If the short edge is
between the moving sites, the second coordinate is their difference.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

def shiftedWindow (r u : ℝ) : Finset ℤ := Finset.Icc ⌈-r-u⌉ ⌊r-u⌋

theorem mem_shiftedWindow {r u : ℝ} {i : ℤ} :
    i ∈ shiftedWindow r u ↔ |(i:ℝ)+u| ≤ r := by
  rw [shiftedWindow, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem card_shiftedWindow {r : ℝ} (hr : 0 ≤ r) (u : ℝ) :
    ((shiftedWindow r u).card:ℝ) ≤ 2*r+1 := by
  rw [shiftedWindow, Int.card_Icc, ← Int.cast_natCast (R := ℝ)]
  by_cases he : (⌊r-u⌋+1-⌈-r-u⌉ : ℤ) < 0
  · rw [Int.toNat_of_nonpos he.le, Int.natCast_zero, Int.cast_zero]
    positivity
  · rw [Int.toNat_of_nonneg (le_of_not_gt he)]
    push_cast
    linarith [Int.floor_le (r-u),Int.le_ceil (-r-u)]

def closeOffsets (ℓ a u v : ℝ) : Finset (ℤ × ℤ) :=
  ((shiftedWindow (4*a) u ×ˢ shiftedWindow (2*ℓ) v) ∪
    (shiftedWindow (2*ℓ) u ×ˢ shiftedWindow (4*a) v)) ∪
  ((shiftedWindow (2*ℓ) u ×ˢ shiftedWindow (4*a) (v-u)).image fun t => (t.1,t.1+t.2))

theorem mem_closeOffsets {ℓ a x u v : ℝ} {i j : ℤ}
    (hd : diameter x (i+u) (j+v) ≤ 2*ℓ) (hg : minGap x (i+u) (j+v) ≤ 4*a) :
    (i,j) ∈ closeOffsets ℓ a (u-x) (v-x) := by
  simp only [diameter,max_le_iff] at hd
  simp only [minGap,min_le_iff] at hg
  rw [closeOffsets, Finset.mem_union, Finset.mem_union]
  rcases hg with (h|h)|h
  · exact .inl (.inl (Finset.mem_product.mpr
      ⟨mem_shiftedWindow.mpr (by rwa [← add_sub_assoc]),
        mem_shiftedWindow.mpr (by rw [← add_sub_assoc]; exact hd.1.2)⟩))
  · exact .inl (.inr (Finset.mem_product.mpr
      ⟨mem_shiftedWindow.mpr (by rw [← add_sub_assoc]; exact hd.1.1),
        mem_shiftedWindow.mpr (by rwa [← add_sub_assoc])⟩))
  · right
    refine Finset.mem_image.mpr ⟨(i,j-i),Finset.mem_product.mpr ⟨?_,?_⟩,by simp⟩
    · rw [mem_shiftedWindow, ← add_sub_assoc]
      exact hd.1.1
    · rw [mem_shiftedWindow, Int.cast_sub, show (j:ℝ)-i+(v-x-(u-x)) = j+v-(i+u) by ring]
      exact h

private theorem card_product_le {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (u v : ℝ) :
    ((shiftedWindow r u ×ˢ shiftedWindow s v).card:ℝ) ≤ (2*r+1) * (2*s+1) := by
  rw [Finset.card_product,Nat.cast_mul]
  exact mul_le_mul (card_shiftedWindow hr u) (card_shiftedWindow hs v)
    (Nat.cast_nonneg _) (by positivity)

theorem card_closeOffsets {ℓ a : ℝ} (hℓ : 1 ≤ ℓ) (ha : 1 ≤ a) (u v : ℝ) :
    ((closeOffsets ℓ a u v).card:ℝ) ≤ 135*a*ℓ := by
  let s := shiftedWindow (4*a) u ×ˢ shiftedWindow (2*ℓ) v
  let t := shiftedWindow (2*ℓ) u ×ˢ shiftedWindow (4*a) v
  let r := shiftedWindow (2*ℓ) u ×ˢ shiftedWindow (4*a) (v-u)
  have hcard : (closeOffsets ℓ a u v).card ≤ s.card + t.card + r.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le)
  have h₁ : ((closeOffsets ℓ a u v).card:ℝ) ≤ s.card + (t.card:ℝ) + r.card :=
    by exact_mod_cast hcard
  have h₂ : 0 ≤ 2*ℓ := by linarith
  have h₃ : 0 ≤ 4*a := by linarith
  have h₄ : (2*(4*a)+1) * (2*(2*ℓ)+1) ≤ 9*a * (5*ℓ) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  refine h₁.trans ((add_le_add (add_le_add (card_product_le h₃ h₂ u v)
    (card_product_le h₂ h₃ u v)) (card_product_le h₂ h₃ u (v-u))).trans ?_)
  linarith

theorem card_layer_offsets {θ : ℝ → ℝ} (hθ : Cutoff θ) {ℓ : ℝ} {n : ℕ}
    (ha : 1 ≤ dyadic ℓ n) (x u v : ℝ) (s : Finset (ℤ × ℤ))
    (h : ∀ i ∈ s, diameter x (i.1+u) (i.2+v) ≤ 2*ℓ ∧ layer θ ℓ n x (i.1+u) (i.2+v) ≠ 0) :
    (s.card:ℝ) ≤ 135*((2:ℝ)^n)⁻¹*ℓ^2 := by
  have hℓ : 0 < ℓ := lt_of_lt_of_le (by positivity : 0 < (1:ℝ)*2^n)
    ((le_div_iff₀ (by positivity)).mp ha)
  have hs : s ⊆ closeOffsets ℓ (dyadic ℓ n) (u-x) (v-x) := by
    intro i hi
    exact mem_closeOffsets (h i hi).1 (layer_support hθ hℓ (h i hi).2).2.le
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans
    ((card_closeOffsets (ha.trans (dyadic_le hℓ.le n)) ha _ _).trans_eq ?_)
  rw [dyadic, div_eq_mul_inv]
  ring

end Hubbard.Line.Cubic
