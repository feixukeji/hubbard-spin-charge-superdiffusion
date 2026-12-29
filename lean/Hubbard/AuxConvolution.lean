module

public import Hubbard.AuxRebuild

/-! # Convolution on consecutive intervals through degree three -/

@[expose] public section
noncomputable section
namespace Hubbard.AuxConvolution
open AuxTile AuxRebuild AuxSplit Finset

abbrev Series (R : Type*) := ℕ → ℕ → ℕ → R

variable {R : Type*} [Ring R]

def product (f g : Series R) : Series R :=
  fun l r k => ∑ m ∈ Icc l r, conv (f l m) (g m r) k

def δ : Series R := fun l r k => if l = r ∧ k = 0 then 1 else 0

scoped infixl:70 " ⋆ᵢ " => product

theorem sub_left (X Y Z : Series R) : (X-Y) ⋆ᵢ Z = X ⋆ᵢ Z - Y ⋆ᵢ Z := by
  funext l r k
  simp only [product,conv,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem sub_right (X Y Z : Series R) : X ⋆ᵢ (Y-Z) = X ⋆ᵢ Y - X ⋆ᵢ Z := by
  funext l r k
  simp only [product,conv,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem add_left (X Y Z : Series R) : (X+Y) ⋆ᵢ Z = X ⋆ᵢ Z + Y ⋆ᵢ Z := by
  funext l r k
  simp only [product,conv,Pi.add_apply,add_mul,sum_add_distrib]

theorem add_right (X Y Z : Series R) : X ⋆ᵢ (Y+Z) = X ⋆ᵢ Y + X ⋆ᵢ Z := by
  funext l r k
  simp only [product,conv,Pi.add_apply,mul_add,sum_add_distrib]

variable {l r k : ℕ}

theorem left_id (X : Series R) (h : l ≤ r) (k : ℕ) : (δ ⋆ᵢ X) l r k = X l r k := by
  unfold product
  rw [sum_eq_single_of_mem l (mem_Icc.mpr ⟨le_rfl,h⟩)]
  · simp [conv,δ,ite_mul]
  · intro m _ hm
    simp [conv,δ,Ne.symm hm]

theorem right_id (X : Series R) (h : l ≤ r) (k : ℕ) : (X ⋆ᵢ δ) l r k = X l r k := by
  unfold product
  rw [sum_eq_single_of_mem r (mem_Icc.mpr ⟨h,le_rfl⟩)]
  · unfold conv
    rw [sum_eq_single_of_mem k (mem_range.mpr (by omega))]
    · simp [δ]
    · intro i hi hi'
      have := mem_range.mp hi
      simp [δ,show k-i ≠ 0 by omega]
  · intro m _ hm
    simp [conv,δ,hm]

theorem triangle (l r : ℕ) (F : ℕ → ℕ → R) :
    (∑ j ∈ Icc l r, ∑ i ∈ Icc l j, F i j) = ∑ i ∈ Icc l r, ∑ j ∈ Icc i r, F i j := by
  have h₁ (j : ℕ) (hj : j ∈ Icc l r) :
      Icc l j = (Icc l r).filter (· ≤ j) := by
    rw [mem_Icc] at hj
    ext a
    simp only [mem_Icc,mem_filter]
    omega
  have h₂ (i : ℕ) (hi : i ∈ Icc l r) :
      Icc i r = (Icc l r).filter (i ≤ ·) := by
    rw [mem_Icc] at hi
    ext a
    simp only [mem_Icc,mem_filter]
    omega
  calc
    _ = ∑ j ∈ Icc l r, ∑ i ∈ Icc l r, if i ≤ j then F i j else 0 :=
      sum_congr rfl fun j hj => by rw [h₁ j hj,sum_filter]
    _ = ∑ i ∈ Icc l r, ∑ j ∈ Icc l r, if i ≤ j then F i j else 0 := sum_comm
    _ = _ := sum_congr rfl fun i hi => by rw [h₂ i hi,sum_filter]

private theorem conv_assoc_three (f g h : ℕ → R) (hk : k ≤ 3) :
    conv (conv f g) h k = conv f (conv g h) k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl|rfl|rfl|rfl <;>
    simp [conv,sum_range_succ,add_mul,mul_add,mul_assoc] <;> abel

theorem assoc (X Y Z : Series R) (l r : ℕ) (hk : k ≤ 3) :
    (X ⋆ᵢ Y ⋆ᵢ Z) l r k = (X ⋆ᵢ (Y ⋆ᵢ Z)) l r k := by
  have h₁ (j : ℕ) :
      conv ((X ⋆ᵢ Y) l j) (Z j r) k =
        ∑ i ∈ Icc l j, conv (conv (X l i) (Y i j)) (Z j r) k := by
    simp only [product,conv,sum_mul]
    exact sum_comm
  have h₂ (i : ℕ) :
      conv (X l i) ((Y ⋆ᵢ Z) i r) k =
        ∑ j ∈ Icc i r, conv (X l i) (conv (Y i j) (Z j r)) k := by
    simp only [product,conv,mul_sum]
    exact sum_comm
  change (∑ j ∈ Icc l r, conv ((X ⋆ᵢ Y) l j) (Z j r) k) =
    ∑ i ∈ Icc l r, conv (X l i) ((Y ⋆ᵢ Z) i r) k
  simp_rw [h₁,h₂,conv_assoc_three _ _ _ hk]
  exact triangle l r (fun i j => conv (X l i) (conv (Y i j) (Z j r)) k)

theorem substitute_left (X Y Z : Series R) (hk : k ≤ 3)
    (h : ∀ m ∈ Icc l r, ∀ i, i ≤ 3 → X l m i = Y l m i) :
    (X ⋆ᵢ Z) l r k = (Y ⋆ᵢ Z) l r k := by
  refine sum_congr rfl fun m hm => sum_congr rfl fun i hi => ?_
  rw [h m hm i (by have := mem_range.mp hi; omega)]

theorem substitute_right (X Y Z : Series R) (hk : k ≤ 3)
    (h : ∀ m ∈ Icc l r, ∀ i, i ≤ 3 → Y m r i = Z m r i) :
    (X ⋆ᵢ Y) l r k = (X ⋆ᵢ Z) l r k := by
  refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
  rw [h m hm (k-i) (by omega)]

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {L : ℕ} (c : Fin L → Spin → A) (U : ℝ) (B : Finset ℕ)

abbrev inverse := (δ : Series (Mat A)) - W' c U B

theorem first_tile (h : l ≤ r) (k : ℕ) :
    (inverse c U B ⋆ᵢ rebuild c U B) l r k = δ l r k := by
  rw [inverse,sub_left,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,left_id _ h]
  rcases h.eq_or_lt with h|h
  · subst r
    simp [product,conv,rebuild_empty c U B le_rfl,W'_empty c U B le_rfl,δ]
  rw [rebuild_eq c U B h,δ,ite_eq_right (by simp [h.ne]),sub_eq_zero]
  have he : Icc l r = insert r (insert l (Ioo l r)) := by
    ext i
    simp only [mem_Icc,mem_insert,mem_Ioo]
    omega
  rw [product,he,sum_insert (by simp [h.ne']),sum_insert (by simp)]
  have end_eq : conv (W' c U B l r) (rebuild c U B r r) k = W' c U B l r k := by
    have hh := right_id (W' c U B) h.le k
    rw [product,sum_eq_single_of_mem r (mem_Icc.mpr ⟨h.le,le_rfl⟩)] at hh
    · simpa [conv,δ,rebuild_empty c U B le_rfl] using hh
    · intro m _ hm
      simp [conv,δ,hm]
  rw [end_eq]
  simp [conv,W'_empty c U B le_rfl]

theorem last_tile (h : l ≤ r) (hk : k ≤ 3) :
    (rebuild c U B ⋆ᵢ inverse c U B) l r k = δ l r k := by
  let T := rebuild c U B
  let V := inverse c U B
  let D := T ⋆ᵢ V - δ
  have hd (i j : ℕ) (hij : i ≤ j) (k : ℕ) (hk : k ≤ 3) : (V ⋆ᵢ D) i j k = 0 := by
    unfold D
    rw [sub_right,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,right_id _ hij,← assoc _ _ _ _ _ hk,
      substitute_left (V ⋆ᵢ T) δ V hk
        (fun m hm a _ => first_tile c U B (mem_Icc.mp hm).1 a),left_id _ hij,sub_self]
  change (T ⋆ᵢ V) l r k = _
  rw [← sub_eq_zero]
  change D l r k = 0
  induction hn : r-l using Nat.strong_induction_on generalizing l k with
  | ind n ih =>
    have he := hd l r h k hk
    unfold V inverse at he
    rw [sub_left,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,left_id _ h,sub_eq_zero] at he
    rw [he]
    refine sum_eq_zero fun m hm => sum_eq_zero fun i _ => ?_
    by_cases ha : m = l
    · subst m
      rw [W'_empty c U B le_rfl,zero_mul]
    · obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
      rw [ih (r-m) (by omega) h₂ (by omega : k-i ≤ 3) rfl,mul_zero]

/-- The marked insertion after subtracting both endpoint sequences. -/
def corrected (D P Q : Series (Mat A)) :=
  inverse c U B ⋆ᵢ D ⋆ᵢ inverse c U B - P - Q + W' c U B ⋆ᵢ P + Q ⋆ᵢ W' c U B

/-- The corrected insertion depends only on the error in the endpoint
identity. The order of the two outer convolution factors is important. -/
theorem corrected_eq (D P Q : Series (Mat A)) (h : l ≤ r) (hk : k ≤ 3) :
    corrected c U B D P Q l r k =
      (inverse c U B ⋆ᵢ (D - P ⋆ᵢ rebuild c U B - rebuild c U B ⋆ᵢ Q) ⋆ᵢ
        inverse c U B) l r k := by
  let V := inverse c U B
  let T := rebuild c U B
  have hP : (V ⋆ᵢ (P ⋆ᵢ T) ⋆ᵢ V) l r k = (V ⋆ᵢ P) l r k := by
    rw [assoc _ _ _ _ _ hk]
    refine substitute_right V (P ⋆ᵢ T ⋆ᵢ V) P hk ?_
    intro m hm i hi
    rw [assoc _ _ _ _ _ hi,substitute_right P (T ⋆ᵢ V) δ hi
      (fun j hj t ht => last_tile c U B (mem_Icc.mp hj).2 ht),right_id P (mem_Icc.mp hm).2]
  have hQ : (V ⋆ᵢ (T ⋆ᵢ Q) ⋆ᵢ V) l r k = (Q ⋆ᵢ V) l r k := by
    refine substitute_left _ Q V hk ?_
    intro m hm i hi
    rw [← assoc _ _ _ _ _ hi,substitute_left (V ⋆ᵢ T) δ Q hi
      (fun j hj t _ => first_tile c U B (mem_Icc.mp hj).1 t),left_id Q (mem_Icc.mp hm).1]
  rw [corrected]
  conv_rhs =>
    rw [sub_right V (D - P ⋆ᵢ T) (T ⋆ᵢ Q),sub_right V D (P ⋆ᵢ T),
      sub_left (V ⋆ᵢ D - V ⋆ᵢ (P ⋆ᵢ T)) (V ⋆ᵢ (T ⋆ᵢ Q)) V,
      sub_left (V ⋆ᵢ D) (V ⋆ᵢ (P ⋆ᵢ T)) V]
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [hP,hQ]
  have h₁ : (V ⋆ᵢ P) l r k = P l r k - (W' c U B ⋆ᵢ P) l r k := by
    rw [show V = δ - W' c U B from rfl,sub_left,Pi.sub_apply,Pi.sub_apply,
      Pi.sub_apply,left_id _ h]
  have h₂ : (Q ⋆ᵢ V) l r k = Q l r k - (Q ⋆ᵢ W' c U B) l r k := by
    rw [show V = δ - W' c U B from rfl,sub_right,Pi.sub_apply,Pi.sub_apply,
      Pi.sub_apply,right_id _ h]
  rw [h₁,h₂]
  unfold V
  abel

theorem sandwich_zero (X Y Z : Series R) (hk : k ≤ 3)
    (hy : ∀ a b, l ≤ a → a ≤ b → b ≤ r → ∀ i, i ≤ 3 → Y a b i = 0) :
    (X ⋆ᵢ Y ⋆ᵢ Z) l r k = 0 := by
  refine sum_eq_zero fun b hb => sum_eq_zero fun j hj => ?_
  have hj' := mem_range.mp hj
  have he : (X ⋆ᵢ Y) l b j = 0 := by
    refine sum_eq_zero fun a ha => sum_eq_zero fun i _ => ?_
    rw [hy a b (mem_Icc.mp ha).1 (mem_Icc.mp ha).2 (mem_Icc.mp hb).2 _ (by omega),mul_zero]
  rw [he,zero_mul]

end Hubbard.AuxConvolution
