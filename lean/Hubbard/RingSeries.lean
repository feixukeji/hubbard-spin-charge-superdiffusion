module

public import Hubbard.AuxConvolution
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Interval series with a moving origin

The label `a` is the site where the readout of the ring starts. Products
are interval convolutions at each fixed origin. The length multiplier
marks one of the sites of an interval.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open AuxTile AuxConvolution AuxRebuild AuxSplit Finset
open scoped Fin.CommRing

variable {R : Type*} [Ring R]

theorem conv_assoc (f g h : ℕ → R) (k : ℕ) :
    conv (conv f g) h k = conv f (conv g h) k := by
  simp only [conv,sum_mul,mul_sum,mul_assoc]
  let F (a b : ℕ) := f a * (g (b-a) * h (k-b))
  have he : (∑ b ∈ range (k+1), ∑ a ∈ range (b+1), F a b) =
      ∑ a ∈ range (k+1), ∑ b ∈ Icc a k, F a b := by
    have hb (b : ℕ) (hb : b ∈ range (k+1)) :
        range (b+1) = (range (k+1)).filter (· ≤ b) := by
      rw [mem_range] at hb
      ext i; simp only [mem_range,mem_filter]; omega
    have ha (a : ℕ) : Icc a k = (range (k+1)).filter (a ≤ ·) := by
      ext i; simp only [mem_range,mem_filter,mem_Icc]; omega
    refine Eq.trans (b := ∑ b ∈ range (k+1), ∑ a ∈ range (k+1), if a ≤ b then F a b else 0)
      (sum_congr rfl (fun b h => by rw [hb b h,sum_filter])) ?_
    rw [sum_comm]
    exact sum_congr rfl fun a _ => by rw [ha,sum_filter]
  refine he.trans (sum_congr rfl fun a ha => ?_)
  rw [mem_range] at ha
  symm
  refine sum_bij (fun b _ => a+b) ?_ ?_ ?_ ?_
  · intro b hb; rw [mem_range] at hb; rw [mem_Icc]; omega
  · intro b _ c _ heq; omega
  · intro b hb
    rw [mem_Icc] at hb
    exact ⟨b-a,mem_range.mpr (by omega),by omega⟩
  · intro b _
    simp only [F,Nat.add_sub_cancel_left,Nat.sub_sub]

theorem product_assoc (X Y Z : Series R) (l r k : ℕ) :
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
  simp_rw [h₁,h₂,conv_assoc]
  exact AuxConvolution.triangle l r (fun i j => conv (X l i) (conv (Y i j) (Z j r)) k)

def mark (X : Series R) : Series R := fun l r k => (r-l) • X l r k

theorem mark_product (X Y : Series R) :
    mark (X ⋆ᵢ Y) = mark X ⋆ᵢ Y + X ⋆ᵢ mark Y := by
  funext l r k
  simp only [mark,product,conv,Pi.add_apply,Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
  obtain ⟨ha,hb⟩ := mem_Icc.mp hm
  rw [show r-l = m-l + (r-m) by omega,add_smul,smul_mul_assoc,mul_smul_comm]

variable {L : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  (c : Fin L → Spin → A) (U : ℝ) (B : Finset ℕ)

theorem last_tile_all {l r : ℕ} (h : l ≤ r) (k : ℕ) :
    (rebuild c U B ⋆ᵢ inverse c U B) l r k = δ l r k := by
  let T := rebuild c U B
  let V := inverse c U B
  let D := T ⋆ᵢ V - δ
  have hd (i j : ℕ) (hij : i ≤ j) (k : ℕ) : (V ⋆ᵢ D) i j k = 0 := by
    unfold D
    rw [sub_right,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,right_id _ hij,
      ← product_assoc,← left_id V hij k,sub_eq_zero]
    refine sum_congr rfl fun m hm => sum_congr rfl fun a _ => ?_
    rw [show (V ⋆ᵢ T) i m a = δ i m a from first_tile c U B (mem_Icc.mp hm).1 a]
  change (T ⋆ᵢ V) l r k = _
  rw [← sub_eq_zero]
  change D l r k = 0
  induction hn : r-l using Nat.strong_induction_on generalizing l k with
  | ind n ih =>
    have he := hd l r h k
    unfold V inverse at he
    rw [sub_left,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,left_id _ h,sub_eq_zero] at he
    rw [he]
    refine sum_eq_zero fun m hm => sum_eq_zero fun i _ => ?_
    by_cases ha : m = l
    · subst m
      rw [W'_empty c U B le_rfl,zero_mul]
    · obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
      rw [ih (r-m) (by omega) h₂ (k-i) rfl,mul_zero]

end Hubbard.RingSeries
