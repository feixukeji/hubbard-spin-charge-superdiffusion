module

public import Hubbard.RingDegree

/-!
# Marking site zero of a labelled ring

The interval weight counts occurrences of the fixed physical site,
independently of the chosen origin. It is additive under cutting an
interval and is exactly one on every full turn of the ring.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open AuxTile AuxSplit AuxConvolution AuxRebuild Finset
open scoped Fin.CommRing

variable {L : ℕ} [NeZero L]

def intervalWeight (a : Fin L) (l r : ℕ) : ℕ :=
  ∑ i ∈ Ico l r, if a + (i : Fin L) = 0 then 1 else 0

theorem intervalWeight_add (a : Fin L) {l m r : ℕ} (hl : l ≤ m) (hr : m ≤ r) :
    intervalWeight a l m + intervalWeight a m r = intervalWeight a l r :=
  sum_Ico_consecutive _ hl hr

theorem intervalWeight_offset (a : Fin L) (l n : ℕ) :
    intervalWeight a l (l+n) = intervalWeight (a+(l:Fin L)) 0 n := by
  rw [intervalWeight,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    intervalWeight,Nat.Ico_zero_eq_range]
  simp only [Nat.cast_add,add_assoc]

theorem intervalWeight_full (a : Fin L) : intervalWeight a 0 L = 1 := by
  rw [intervalWeight,Nat.Ico_zero_eq_range,← Fin.sum_univ_eq_sum_range]
  simp [Fin.cast_val_eq_self,add_eq_zero_iff_neg_eq]

variable {R : Type*} [Ring R]

def fixedMark (a : Fin L) (X : Series R) : Series R :=
  fun l r k => intervalWeight a l r • X l r k

theorem fixedMark_product (a : Fin L) (X Y : Series R) :
    fixedMark a (X ⋆ᵢ Y) = fixedMark a X ⋆ᵢ Y + X ⋆ᵢ fixedMark a Y := by
  funext l r k
  simp only [fixedMark,product,conv,Pi.add_apply,Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
  obtain ⟨hl,hr⟩ := mem_Icc.mp hm
  rw [← intervalWeight_add a hl hr,add_smul,smul_mul_assoc,mul_smul_comm]

variable {A : Type*} [Ring A]

theorem close_fixedMark (X : Family L A) (k : ℕ) :
    close (fun a => fixedMark a (X a)) k = close X k := by
  simp only [close,fixedMark,intervalWeight_full,one_smul]

theorem Coherent.fixedMark {X : Family L A} (hx : Coherent X) :
    Coherent (fun a => RingSeries.fixedMark a (X a)) := by
  intro a l n hn
  funext k
  simp only [RingSeries.fixedMark,hx a l n hn,intervalWeight_offset]

variable [StarRing A] [Algebra ℂ A] (c : Fin L → Spin → A) (U : ℝ)

theorem fixedMark_tiled (a : Fin L) {l r : ℕ} (h : l ≤ r) (k : ℕ) :
    fixedMark a (rebuild c U (range L)) l r k =
      (rebuild c U (range L) ⋆ᵢ fixedMark a (W' c U (range L)) ⋆ᵢ
        rebuild c U (range L)) l r k := by
  let X := W' c U (range L)
  let T := rebuild c U (range L)
  let V := inverse c U (range L)
  have hd : fixedMark a (δ : Series (Mat A)) = 0 := by
    funext i j d
    rw [fixedMark,δ]
    split
    · rename_i he
      simp [he.1,intervalWeight]
    · rw [smul_zero]; rfl
  have hv : fixedMark a V = -fixedMark a X := by
    funext i j d
    have hz := congrFun (congrFun (congrFun hd i) j) d
    simp only [fixedMark,V,inverse,X,Pi.sub_apply,smul_sub,Pi.neg_apply] at hz ⊢
    rw [hz]; simp
  have hh : V ⋆ᵢ fixedMark a T = fixedMark a X ⋆ᵢ T := by
    have hs := congrArg (fixedMark a) (AuxInsertion.first_all c U (range L))
    rw [fixedMark_product,hd,hv] at hs
    have he : (-fixedMark a X) ⋆ᵢ T = -(fixedMark a X ⋆ᵢ T) := by
      funext i j d
      simp only [product,conv,Pi.neg_apply,neg_mul,sum_neg_distrib]
    rw [he,neg_add_eq_zero] at hs
    exact hs.symm
  rw [AuxInsertion.assoc_all,← hh,← AuxInsertion.assoc_all,AuxInsertion.last_all,left_id _ h]

variable [StarModule ℂ A] {c}

theorem Supported.fixedMark {X : Family L A} (hx : Supported c X) :
    Supported c (fun a => RingSeries.fixedMark a (X a)) := by
  intro a l r k h hr i j
  change RingSeries.fixedMark a (X a) l r k i j ∈ _
  rw [RingSeries.fixedMark,Matrix.smul_apply]
  exact (localAlg _ _ _).nsmul_mem (hx a l r k h hr i j) _

private theorem interchange_fixed_mark (hc : CAR c) (k : ℕ) :
    close (times (fun a => mark (tile c U a)) (fun a => fixedMark a (tiled c U a))) k =
      close (times (fun a => fixedMark a (tile c U a)) (fun a => mark (tiled c U a))) k := by
  let P := times (fun a => mark (tile c U a)) (tiled c U)
  let Q := times (fun a => fixedMark a (tile c U a)) (tiled c U)
  have hp : Coherent P := (coherent_tile c U).mark.times (coherent_tiled c U)
  have hq : Coherent Q := (coherent_tile c U).fixedMark.times (coherent_tiled c U)
  have hp' : Supported c P := (supported_tile c U).mark.times (supported_tiled c U)
  have hq' : Supported c Q := (supported_tile c U).fixedMark.times (supported_tiled c U)
  refine Eq.trans (b := close (times P Q) k) ?_ ((cyclic hc hp hq hp' hq' k).trans ?_)
  · unfold P
    rw [close_assoc]
    refine congr_close k fun a => ?_
    unfold times
    refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
    have he := fixedMark_tiled (read c a) U a (mem_Icc.mp hm).2 (k-i)
    rw [AuxInsertion.assoc_all] at he
    exact congrArg (mark (tile c U a) 0 m i * ·) he
  · unfold Q
    rw [close_assoc]
    refine congr_close k fun a => ?_
    unfold times
    refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
    have he := mark_tiled (read c a) U (mem_Icc.mp hm).2 (k-i)
    rw [AuxInsertion.assoc_all] at he
    exact congrArg (fixedMark a (tile c U a) 0 m i * ·) he.symm

/-- Equivalent enumeration by the unique tile containing physical site zero. -/
theorem ringTrace_fixedMark (hc : CAR c) (k : ℕ) :
    ringTrace c U k = close (times (fun a => fixedMark a (tile c U a)) (tiled c U)) k := by
  have he : close (times (fun a => mark (tile c U a)) (tiled c U)) k =
      L • close (times (fun a => fixedMark a (tile c U a)) (tiled c U)) k := by
    have hf (P Q : Family L A) :
        (fun a => fixedMark a (times P Q a)) =
          times (fun a => fixedMark a (P a)) Q + times P (fun a => fixedMark a (Q a)) :=
      funext fun a => fixedMark_product a (P a) (Q a)
    have hm (P Q : Family L A) :
        (fun a => mark (times P Q a)) =
          times (fun a => mark (P a)) Q + times P (fun a => mark (Q a)) :=
      funext fun a => mark_product (P a) (Q a)
    rw [← close_fixedMark,← close_mark,hf,hm,close_add,close_add,interchange_fixed_mark U hc]
    have h (a : Fin L) (Z : Series (Mat A)) : fixedMark a (mark Z) = mark (fixedMark a Z) :=
      funext fun _ => funext fun _ => funext fun _ => smul_comm _ _ _
    simp only [h]
  have hL : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [ringTrace,he,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hL]

end Hubbard.RingSeries
