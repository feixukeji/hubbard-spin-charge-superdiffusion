module

public import Hubbard.AuxResidual

/-!
# Untruncated coefficient and interval convolutions

Both associativity proofs use triangular summation. The all-degree
first-tile recursion then gives the right inverse by cancellation.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxInsertion
open AuxConvolution AuxTile AuxRebuild AuxSplit Finset

variable {R : Type*} [Ring R]

theorem triangle (l r : ℕ) (f : ℕ → ℕ → R) :
    (∑ n ∈ Icc l r, ∑ m ∈ Icc l n, f m n) =
      ∑ m ∈ Icc l r, ∑ n ∈ Icc m r, f m n := by
  calc
    _ = ∑ n ∈ Icc l r, ∑ m ∈ Icc l r, if m ≤ n then f m n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      have := mem_Icc.mp hn
      rw [← sum_filter, show (Icc l r).filter (· ≤ n) = Icc l n by
        ext m; simp only [mem_filter, mem_Icc]; omega]
    _ = ∑ m ∈ Icc l r, ∑ n ∈ Icc l r, if m ≤ n then f m n else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun m hm => ?_
      have := mem_Icc.mp hm
      rw [← sum_filter, show (Icc l r).filter (m ≤ ·) = Icc m r by
        ext n; simp only [mem_filter, mem_Icc]; omega]

theorem conv_assoc (f g h : ℕ → R) (k : ℕ) :
    conv (conv f g) h k = conv f (conv g h) k := by
  simp only [conv, sum_mul, mul_sum, mul_assoc, Nat.range_succ_eq_Icc_zero]
  rw [triangle 0 k (fun i j => f i * (g (j-i) * h (k-j)))]
  refine sum_congr rfl fun i hi => ?_
  have := mem_Icc.mp hi
  refine sum_bij (fun j _ => j-i) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj ⊢
    omega
  · intro j hj n hn he
    rw [mem_Icc] at hj hn
    omega
  · intro j hj
    rw [mem_Icc] at hj
    exact ⟨i+j, mem_Icc.mpr (by omega), by omega⟩
  · intro j hj
    rw [mem_Icc] at hj
    rw [show k-i-(j-i) = k-j by omega]

theorem conv_sum_left {ι : Type*} (s : Finset ι) (f : ι → ℕ → R) (g : ℕ → R) (k : ℕ) :
    conv (fun i => ∑ x ∈ s, f x i) g k = ∑ x ∈ s, conv (f x) g k := by
  simp only [conv, sum_mul]
  exact sum_comm

theorem conv_sum_right {ι : Type*} (s : Finset ι) (f : ℕ → R) (g : ι → ℕ → R) (k : ℕ) :
    conv f (fun i => ∑ x ∈ s, g x i) k = ∑ x ∈ s, conv f (g x) k := by
  simp only [conv, mul_sum]
  exact sum_comm

theorem assoc_all (X Y Z : Series R) : X ⋆ᵢ Y ⋆ᵢ Z = X ⋆ᵢ (Y ⋆ᵢ Z) := by
  funext l r k
  unfold product
  simp_rw [conv_sum_left, conv_sum_right, conv_assoc]
  exact triangle l r (fun m n => conv (X l m) (conv (Y m n) (Z n r)) k)

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {L l r : ℕ}
  (c : Fin L → Spin → A) (U : ℝ) (B : Finset ℕ)

theorem first_all : inverse c U B ⋆ᵢ rebuild c U B = δ := by
  funext i j k
  rcases le_or_gt i j with h|h
  · exact first_tile c U B h k
  · simp [product, Icc_eq_empty_of_lt h, δ, h.ne']

theorem without_empty (h : l ≤ r) (k : ℕ) :
    (W' c U B ⋆ᵢ rebuild c U B) l r k = rebuild c U B l r k - δ l r k := by
  have he := first_tile c U B h k
  rw [inverse, sub_left, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, left_id _ h] at he
  rw [← he]
  abel

theorem last_all : rebuild c U B ⋆ᵢ inverse c U B = δ := by
  let T := rebuild c U B
  let V := inverse c U B
  let E := T ⋆ᵢ V - δ
  have cancel (i j k : ℕ) (hij : i ≤ j) : (V ⋆ᵢ E) i j k = 0 := by
    have he : V ⋆ᵢ T = δ := first_all c U B
    unfold E
    rw [sub_right, ← assoc_all, he, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      left_id _ hij, right_id _ hij, sub_self]
  funext i j k
  rcases le_or_gt i j with hij|hij
  · rw [← sub_eq_zero]
    change E i j k = 0
    induction hn : j-i using Nat.strong_induction_on generalizing i k with
    | ind n ih =>
      have he := cancel i j k hij
      unfold V inverse at he
      rw [sub_left, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, left_id _ hij, sub_eq_zero] at he
      rw [he]
      refine sum_eq_zero fun m hm => sum_eq_zero fun a _ => ?_
      obtain ⟨him, hmj⟩ := mem_Icc.mp hm
      rcases him.eq_or_lt with h|h
      · subst m
        rw [W'_empty c U B le_rfl, zero_mul]
      · rw [ih (j-m) (by omega) m (k-a) hmj rfl, mul_zero]
  · simp [product, Icc_eq_empty_of_lt hij, δ, hij.ne']

end Hubbard.AuxInsertion
