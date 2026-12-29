module

public import Hubbard.RingCorrection
public import Hubbard.AuxInsertion

/-! # Internal differentiation with a distinguished site in the first tile -/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open AuxTile AuxSplit AuxRebuild AuxConvolution AuxEndpoint AuxEnds Finset
open AuxInsertion (single pair split_term conv_sum_left conv_sum_right join_suffix assoc_all)

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  {L l r : ℕ} (c : Fin L → Spin → A) (U μ : ℝ)
local notation "X" => W' c U (range L)
local notation "T" => rebuild c U (range L)
local notation "D" => internal c U μ
local notation "V" => inverse c U (range L)

def raw : Series (Mat A) := V ⋆ᵢ D ⋆ᵢ V

def pairFirst : Series (Mat A) := fun a b k =>
  ∑ m ∈ Icc a b, (m-a) • matrixDeriv (AuxInsertion.join c m) (conv (X a m) (X m b) k)

def pairSecond : Series (Mat A) := fun a b k =>
  ∑ m ∈ Icc a b, matrixDeriv (AuxInsertion.join c m) (conv (X a m) (mark X m b) k)

theorem mark_pair (l r k : ℕ) :
    mark (pair c U) l r k = pairFirst c U l r k + pairSecond c U l r k := by
  rw [mark,pair,pairFirst,pairSecond,Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  rw [mem_Icc] at hm
  rw [show r-l = m-l + (r-m) by omega,add_smul]
  simp only [conv,mark,Finset.smul_sum,mul_smul_comm,map_sum,map_nsmul]

theorem mark_tiled (h : l ≤ r) (k : ℕ) :
    mark T l r k = (T ⋆ᵢ mark X ⋆ᵢ T) l r k := by
  have h₁ : V ⋆ᵢ T = δ := AuxInsertion.first_all c U _
  have h₂ : T ⋆ᵢ V = δ := AuxInsertion.last_all c U _
  have hd : mark (δ : Series (Mat A)) = 0 := by
    funext i j d
    rw [mark,δ]
    split
    · next he => rw [he.1,Nat.sub_self,zero_smul]; rfl
    · rw [smul_zero]; rfl
  have hv : mark V = -mark X := by
    funext i j d
    have hz := congrFun (congrFun (congrFun hd i) j) d
    simp only [mark,inverse,Pi.sub_apply,smul_sub,Pi.neg_apply] at hz ⊢
    rw [hz]; simp
  have hh : V ⋆ᵢ mark T = mark X ⋆ᵢ T := by
    have hs := congrArg mark h₁
    rw [mark_product,hd,hv] at hs
    have he : (-mark X) ⋆ᵢ T = -(mark X ⋆ᵢ T) := by
      funext i j d
      simp only [product,conv,Pi.neg_apply,neg_mul,sum_neg_distrib]
    rw [he,neg_add_eq_zero] at hs
    exact hs.symm
  rw [assoc_all,← hh,← assoc_all,h₂,left_id _ h]

theorem internal_remove (l r k : ℕ) :
    ((mark X ⋆ᵢ T) ⋆ᵢ (V ⋆ᵢ D)) l r k = (mark X ⋆ᵢ D) l r k := by
  rw [assoc_all,← assoc_all T V,AuxInsertion.last_all]
  refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
  rw [left_id _ (mem_Icc.mp hm).2]

theorem raw_restore (h : l ≤ r) (k : ℕ) :
    (raw c U μ ⋆ᵢ T) l r k = (V ⋆ᵢ D) l r k := by
  rw [raw,assoc_all (V ⋆ᵢ D),AuxInsertion.first_all,right_id _ h]

variable [StarModule ℂ A] {c}

theorem pairFirst_product (hc : CAR c) (l r k : ℕ) :
    (pairFirst c U ⋆ᵢ T) l r k =
      ∑ m ∈ Icc l r, (m-l) • matrixDeriv (AuxInsertion.join c m)
        (conv (X l m) ((X ⋆ᵢ T) m r) k) := by
  let F := fun m n i => (m-l) • matrixDeriv (AuxInsertion.join c m) (conv (X l m) (X m n) i)
  calc
    _ = ∑ n ∈ Icc l r, ∑ m ∈ Icc l n, conv (F m n) (T n r) k :=
      sum_congr rfl fun n _ => conv_sum_left _ (fun m => F m n) _ _
    _ = ∑ m ∈ Icc l r, ∑ n ∈ Icc m r, conv (F m n) (T n r) k :=
      triangle l r fun m n => conv (F m n) (T n r) k
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      unfold product
      rw [conv_sum_right,map_sum,Finset.smul_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [← conv_assoc]
      rcases (mem_Icc.mp hn).1.eq_or_lt with h|h
      · subst n
        simp [F,conv,W'_empty c U (range L) le_rfl]
      · simp only [F,conv,map_sum,matrixDeriv_mul,join_suffix U hc h,mul_zero,add_zero,
          Finset.smul_sum,sum_mul,smul_mul_assoc]

theorem marked_derivative (hc : CAR c) (hr : r ≤ L) (k : ℕ) :
    matrixDeriv (ham c U μ l r) ((mark X ⋆ᵢ T) l r k) =
      (mark (single c U μ) ⋆ᵢ T) l r k + (mark X ⋆ᵢ D) l r k +
        (pairFirst c U ⋆ᵢ T) l r k := by
  rw [pairFirst_product U hc]
  simp only [product,map_sum,← sum_add_distrib]
  refine sum_congr rfl fun m hm => ?_
  have h := congrArg ((m-l) • ·) (split_term U μ hc (mem_Icc.mp hm).1 (mem_Icc.mp hm).2 hr k)
  simp only [mark,conv,map_sum,smul_mul_assoc,map_nsmul,Finset.smul_sum,smul_add] at h ⊢
  exact h

/-- An internal bond can touch the distinguished tile on either side.
`pairSecond` is the term accounted for separately at the seam. -/
theorem seam_complement (hc : CAR c) (hr : r ≤ L) (k : ℕ) :
    matrixDeriv (ham c U μ l r) ((mark X ⋆ᵢ T) l r k) +
      (pairSecond c U ⋆ᵢ T) l r k =
      (mark (raw c U μ) ⋆ᵢ T) l r k + (mark X ⋆ᵢ D) l r k := by
  have he : (mark (raw c U μ) ⋆ᵢ T) l r k =
      ((mark (single c U μ) + pairFirst c U + pairSecond c U) ⋆ᵢ T) l r k := by
    refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
    have hm' := (mem_Icc.mp hm).2.trans hr
    have h₀ := mark_pair c U l m i
    rw [mark] at h₀
    rw [mark,raw,AuxInsertion.insertion U μ hc (mem_Icc.mp hm).1 hm',← AuxInsertion.pair_eq,
      smul_add,h₀]
    simp only [Pi.add_apply,mark,single,add_assoc]
  rw [marked_derivative U μ hc hr,he,add_left,add_left]
  simp only [Pi.add_apply]
  abel

end Hubbard.RingSeries
