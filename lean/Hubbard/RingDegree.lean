module

public import Hubbard.RingTraceDerivative

/-! # Marking one unit of degree instead of one site of a cyclic tiling -/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open AuxTile AuxSplit AuxRebuild AuxConvolution Finset

variable {R : Type*} [Ring R]

def degree (X : Series R) : Series R := fun l r k => k • X l r k

theorem degree_product (X Y : Series R) :
    degree (X ⋆ᵢ Y) = degree X ⋆ᵢ Y + X ⋆ᵢ degree Y := by
  funext l r k
  simp only [degree,product,conv,Pi.add_apply,Finset.smul_sum,← sum_add_distrib]
  refine sum_congr rfl fun m _ => sum_congr rfl fun i hi => ?_
  rw [smul_mul_assoc,mul_smul_comm,← add_smul,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

variable {L l r : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  (c : Fin L → Spin → A) (U : ℝ)
local notation "X₀" => W' c U (range L)
local notation "T₀" => rebuild c U (range L)
local notation "V₀" => inverse c U (range L)

theorem degree_tiled (h : l ≤ r) (k : ℕ) :
    degree T₀ l r k = (T₀ ⋆ᵢ degree X₀ ⋆ᵢ T₀) l r k := by
  have hd : degree (δ : Series (Mat A)) = 0 := by
    funext i j d
    rw [degree,δ]
    split
    · next he => rw [he.2,zero_smul]; rfl
    · rw [smul_zero]; rfl
  have hv : degree V₀ = -degree X₀ := by
    funext i j d
    have hz := congrFun (congrFun (congrFun hd i) j) d
    simp only [degree,inverse,Pi.sub_apply,smul_sub,Pi.neg_apply] at hz ⊢
    rw [hz]; simp
  have hh : V₀ ⋆ᵢ degree T₀ = degree X₀ ⋆ᵢ T₀ := by
    have hs := congrArg degree (AuxInsertion.first_all c U (range L))
    rw [degree_product,hd,hv] at hs
    have he : (-degree X₀) ⋆ᵢ T₀ = -(degree X₀ ⋆ᵢ T₀) := by
      funext i j d
      simp only [product,conv,Pi.neg_apply,neg_mul,sum_neg_distrib]
    rw [he,neg_add_eq_zero] at hs
    exact hs.symm
  rw [AuxInsertion.assoc_all,← hh,← AuxInsertion.assoc_all,AuxInsertion.last_all,left_id _ h]

omit [StarRing A] [Algebra ℂ A] in
theorem close_degree (X : Family L A) (k : ℕ) :
    close (fun a => degree (X a)) k = k • close X k := by
  simp only [close,degree,Matrix.trace_smul,Finset.smul_sum]

variable {X Y : Family L A} [NeZero L] [StarModule ℂ A]

omit [StarRing A] [Algebra ℂ A] [StarModule ℂ A] in
theorem Coherent.degree (hx : Coherent X) : Coherent (fun a => degree (X a)) := by
  intro a l n hn
  funext k
  simp only [RingSeries.degree,hx a l n hn]

omit [NeZero L] in
theorem Supported.degree (hx : Supported c X) : Supported c (fun a => degree (X a)) := by
  intro a l r k h hr i j
  change RingSeries.degree (X a) l r k i j ∈ _
  rw [RingSeries.degree,Matrix.smul_apply]
  exact (localAlg _ _ _).nsmul_mem (hx a l r k h hr i j) _

variable {c}

private theorem mixed_marks (hc : CAR c) (k : ℕ) :
    close (times (fun a => mark (tile c U a)) (fun a => degree (tiled c U a))) k =
      close (times (fun a => degree (tile c U a)) (fun a => mark (tiled c U a))) k := by
  let P := times (fun a => mark (tile c U a)) (tiled c U)
  let Q := times (fun a => degree (tile c U a)) (tiled c U)
  have hp : Coherent P := (coherent_tile c U).mark.times (coherent_tiled c U)
  have hq : Coherent Q := (coherent_tile c U).degree.times (coherent_tiled c U)
  have hp' : Supported c P := (supported_tile c U).mark.times (supported_tiled c U)
  have hq' : Supported c Q := (Supported.degree c (supported_tile c U)).times (supported_tiled c U)
  refine Eq.trans (b := close (times P Q) k) ?_ ((cyclic hc hp hq hp' hq' k).trans ?_)
  · unfold P
    rw [close_assoc]
    refine congr_close k fun a => ?_
    unfold times
    refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
    have he := degree_tiled (read c a) U (mem_Icc.mp hm).2 (k-i)
    rw [AuxInsertion.assoc_all] at he
    exact congrArg (mark (tile c U a) 0 m i * ·) he
  · unfold Q
    rw [close_assoc]
    refine congr_close k fun a => ?_
    unfold times
    refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
    have he := mark_tiled (read c a) U (mem_Icc.mp hm).2 (k-i)
    rw [AuxInsertion.assoc_all] at he
    exact congrArg (degree (tile c U a) 0 m i * ·) he.symm

theorem site_degree_marks (hc : CAR c) (k : ℕ) :
    k • close (times (fun a => mark (tile c U a)) (tiled c U)) k =
      L • close (times (fun a => degree (tile c U a)) (tiled c U)) k := by
  rw [← close_degree,← close_mark]
  have hd (P Q : Family L A) :
      (fun a => degree (times P Q a)) =
        times (fun a => degree (P a)) Q + times P (fun a => degree (Q a)) :=
    funext fun a => degree_product (P a) (Q a)
  have hm (P Q : Family L A) :
      (fun a => mark (times P Q a)) =
        times (fun a => mark (P a)) Q + times P (fun a => mark (Q a)) :=
    funext fun a => mark_product (P a) (Q a)
  rw [hd,hm,close_add,close_add,mixed_marks U hc]
  congr 1
  have he (Z : Series (Mat A)) : degree (mark Z) = mark (degree Z) :=
    funext fun _ => funext fun _ => funext fun _ => smul_comm _ _ _
  simp only [he]

/-- A nonconstant trace coefficient can be enumerated by first choosing
a positive-degree tile. Degree-zero singletons in the gaps carry no labels. -/
theorem degree_trace (hc : CAR c) {k : ℕ} (hk : 0 < k) :
    ringTrace c U k = (k:ℂ)⁻¹ • close
      (times (fun a => degree (tile c U a)) (tiled c U)) k := by
  have h := site_degree_marks U hc k
  rw [← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ] at h
  have hL : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hK : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [ringTrace,← smul_right_inj hK,smul_comm,smul_inv_smul₀ hK,h,inv_smul_smul₀ hL]

end Hubbard.RingSeries
