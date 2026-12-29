module

public import Hubbard.AuxInsertionJoin

/-!
# Removing the unmarked prefix and suffix of a differentiated tiling

After subtracting the derivative on the suffix of a first tile, what
remains is the derivative on the tile and the joining bond. In the latter
term separate the next tile; the rest commutes with the joining bond.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxInsertion
open AuxConvolution AuxSplit AuxTile AuxRebuild AuxEndpoint AuxEnds Finset

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {L l m r : ℕ} (c : Fin L → Spin → A) (U μ : ℝ)

local notation "𝕏" => W' c U (range L)
local notation "𝕋" => rebuild c U (range L)
local notation "𝕍" => inverse c U (range L)

def single : Series (Mat A) := fun l r k => matrixDeriv (ham c U μ l r) (𝕏 l r k)

/-- Including both endpoints in this sum is harmless since `W'` vanishes
on empty intervals. It permits the same triangle of indices as `product`. -/
def pair : Series (Mat A) := fun l r k =>
  ∑ m ∈ Icc l r, matrixDeriv (join c m) (conv (𝕏 l m) (𝕏 m r) k)

theorem pair_eq (l r k : ℕ) : pair c U l r k =
    ∑ m ∈ Ioo l r, matrixDeriv (join c m) (conv (𝕏 l m) (𝕏 m r) k) := by
  symm
  refine sum_subset (fun m hm => ?_) ?_
  · exact mem_Icc.mpr ⟨(mem_Ioo.mp hm).1.le, (mem_Ioo.mp hm).2.le⟩
  · intro m hm hn
    rw [mem_Icc] at hm
    rw [mem_Ioo] at hn
    rcases (by omega : m = l ∨ m = r) with rfl|rfl <;>
      simp [conv, W'_empty c U (range L) le_rfl]

variable [StarModule ℂ A] {c}

theorem pair_product (hc : CAR c) (l r k : ℕ) :
    (pair c U ⋆ᵢ 𝕋) l r k =
      ∑ m ∈ Icc l r, matrixDeriv (join c m) (conv (𝕏 l m) ((𝕏 ⋆ᵢ 𝕋) m r) k) := by
  let F := fun m n i => matrixDeriv (join c m) (conv (𝕏 l m) (𝕏 m n) i)
  calc
    _ = ∑ n ∈ Icc l r, ∑ m ∈ Icc l n, conv (F m n) (𝕋 n r) k :=
      sum_congr rfl fun n _ => conv_sum_left _ (fun m => F m n) _ _
    _ = ∑ m ∈ Icc l r, ∑ n ∈ Icc m r, conv (F m n) (𝕋 n r) k :=
      triangle l r fun m n => conv (F m n) (𝕋 n r) k
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      unfold product
      rw [conv_sum_right, map_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [← conv_assoc]
      rcases (mem_Icc.mp hn).1.eq_or_lt with h|h
      · subst n
        simp [F, conv, W'_empty c U (range L) le_rfl]
      · simp only [F, conv, map_sum, matrixDeriv_mul, join_suffix U hc h, mul_zero, add_zero]

theorem split_term (hc : CAR c) (hl : l ≤ m) (hm : m ≤ r) (hr : r ≤ L) (k : ℕ) :
    matrixDeriv (ham c U μ l r) (conv (𝕏 l m) (𝕋 m r) k) =
      conv (single c U μ l m) (𝕋 m r) k + conv (𝕏 l m) (internal c U μ m r) k +
      matrixDeriv (join c m) (conv (𝕏 l m) ((𝕏 ⋆ᵢ 𝕋) m r) k) := by
  simp only [conv, map_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [without_empty c U (range L) hm]
  unfold single internal
  rcases hl.eq_or_lt with h|h
  · subst m
    simp [W'_empty c U (range L) le_rfl]
  rcases hm.eq_or_lt with h'|h'
  · subst m
    by_cases ht : k-i = 0 <;>
      simp [rebuild_empty c U (range L) le_rfl, δ, ht, deriv_unit]
  · rw [δ, ite_eq_right (by simp [h'.ne]), sub_zero]
    exact deriv_split U μ hc h h' hr (W'_mem c U _ l m i) (rebuild_mem c U _ m r (k-i))

/-- The inverse on the left removes all contributions with an unaffected
first tile. The remaining suffix is a full rebuilt interval. -/
theorem remove_prefix (hc : CAR c) (hl : l ≤ r) (hr : r ≤ L) (k : ℕ) :
    (𝕍 ⋆ᵢ internal c U μ) l r k = ((single c U μ + pair c U) ⋆ᵢ 𝕋) l r k := by
  have hd : internal c U μ l r k = matrixDeriv (ham c U μ l r) ((𝕏 ⋆ᵢ 𝕋) l r k) := by
    rw [without_empty c U (range L) hl, map_sub, δ]
    split <;> simp [internal, deriv_unit]
  have hs : matrixDeriv (ham c U μ l r) ((𝕏 ⋆ᵢ 𝕋) l r k) =
      (single c U μ ⋆ᵢ 𝕋) l r k + (𝕏 ⋆ᵢ internal c U μ) l r k + (pair c U ⋆ᵢ 𝕋) l r k := by
    rw [pair_product U hc]
    simp only [product, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    exact split_term U μ hc (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 hr k
  rw [inverse, sub_left, add_left]
  simp only [Pi.sub_apply, Pi.add_apply, left_id _ hl, hd, hs]
  abel

/-- The uncorrected physical insertion is a single differentiated tile
or a differentiated joining bond of two adjacent tiles, at every order. -/
theorem insertion (hc : CAR c) (hl : l ≤ r) (hr : r ≤ L) (k : ℕ) :
    (𝕍 ⋆ᵢ internal c U μ ⋆ᵢ 𝕍) l r k =
      matrixDeriv (ham c U μ l r) (𝕏 l r k) +
      ∑ m ∈ Ioo l r, matrixDeriv (join c m) (conv (𝕏 l m) (𝕏 m r) k) := by
  calc
    _ = ((single c U μ + pair c U) ⋆ᵢ 𝕋 ⋆ᵢ 𝕍) l r k := by
      refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
      rw [remove_prefix U μ hc (mem_Icc.mp hm).1 ((mem_Icc.mp hm).2.trans hr)]
    _ = (single c U μ + pair c U) l r k := by
      rw [assoc_all, last_all, right_id _ hl]
    _ = _ := by simp only [Pi.add_apply, single, pair_eq]

end Hubbard.AuxInsertion
