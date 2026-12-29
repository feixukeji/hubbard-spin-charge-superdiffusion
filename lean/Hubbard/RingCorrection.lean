module

public import Hubbard.RingCyclic

/-! # Endpoint insertions cancel on the labelled ring -/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Finset AuxConvolution AuxRebuild AuxEndpoint AuxTile AuxPhysical AuxSplit
open scoped Fin.CommRing

variable {L : ℕ} [NeZero L] {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  (c : Fin L → Spin → A) (U : ℝ)

def first : Family L A := fun a => left (read c a) U
def last : Family L A := fun a => right (read c a) U

private theorem initial (a : Fin L) (l : ℕ) (hl : l < L) :
    spinAt (read c a) l = spinAt (read c (a+l)) 0 := by
  rw [spinAt,dite_eq_left hl,spinAt,dite_eq_left (by omega)]
  have he : (⟨l,hl⟩ : Fin L) = (l : Fin L) := (Fin.cast_val_eq_self (⟨l,hl⟩ : Fin L)).symm
  change S (read c a) ⟨l,hl⟩ = S (read c (a+l)) 0
  rw [he]
  simp only [S,bilinear,Yangian.E,read,zero_add,add_comm (l:Fin L) a]

private theorem outgoing (a : Fin L) (l : ℕ) (hl : l+1 < L) :
    currentAt (read c a) l = currentAt (read c (a+l)) 0 := by
  rw [currentAt,dite_eq_left hl,currentAt,dite_eq_left (by omega)]
  have he (i : ℕ) (hi : i < L) : (⟨i,hi⟩ : Fin L) = (i : Fin L) :=
    (Fin.cast_val_eq_self (⟨i,hi⟩ : Fin L)).symm
  have hu : (l:Fin L) + 1 + a = 1 + (a+l) := by abel
  simp only [j,bilinear,Yangian.E,read,he,Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add,
    add_comm (l:Fin L) a,hu]

theorem coherent_first : Coherent (first c U) := by
  intro a l n hn
  funext k
  have h₀ : n ≤ L := by omega
  by_cases h₁ : n = 1
  · subst n
    simp only [first,left,ite_eq_left hn,ite_eq_left h₀,siteTwo,siteThree,initial c a l (by omega)]
    split <;> simp
  by_cases h₂ : n = 2
  · subst n
    have hi := initial c a l (by omega)
    have hj := outgoing c a l (by omega)
    simp only [first,left,ite_eq_left hn,ite_eq_left h₀]
    split <;> simp [bondLeft,contactL,hi,hj]
  simp only [first,left,ite_eq_left hn,ite_eq_left h₀]
  split <;> simp [h₁,h₂]

variable [StarModule ℂ A]

omit [NeZero L] in
private theorem left_mem (l r k : ℕ) (hr : r ≤ L) :
    MatIn (localAlg c l r) (left c U l r k) := by
  have hs (hl : l < r) (a : Fin 3) : spinAt c l a ∈ localAlg c l r := by
    have hx : (⟨l,hl.trans_le hr⟩ : Fin L) ∈ sites L l r := by simp [sites,hl]
    rw [spinAt,dite_eq_left (hl.trans_le hr)]
    exact bilinear_mem c hx hx _
  have hj (hl : l+1 < r) (a : Fin 3) : currentAt c l a ∈ localAlg c l r := by
    have hx : (⟨l,by omega⟩ : Fin L) ∈ sites L l r := by simp [sites]; omega
    have hy : (⟨l+1,hl.trans_le hr⟩ : Fin L) ∈ sites L l r := by simp [sites,hl]
    rw [currentAt,dite_eq_left (hl.trans_le hr)]
    exact (localAlg c l r).smul_mem
      (sub_mem (bilinear_mem c hx hy a) (bilinear_mem c hy hx a)) (-Complex.I)
  have hh (hl : l+1 < r) (a : Fin 3) : contactL c l a ∈ localAlg c l r := by
    have ha := hs (by omega)
    have hb := hj hl
    rw [contactL,AuxEnds.epsComm_apply,Ring.lie_def,Ring.lie_def]
    exact sub_mem (sub_mem (mul_mem (ha _) (hb _)) (mul_mem (hb _) (ha _)))
      (sub_mem (mul_mem (ha _) (hb _)) (mul_mem (hb _) (ha _)))
  rcases k with _|_|_|_|k
  · simpa only [left_zero] using (MatIn.zero (R := localAlg c l r))
  · rw [show 0+1 = (1:ℕ) by rfl,left_one]; exact MatIn.zero
  all_goals simp only [left,ite_eq_left hr]
  · split
    · exact ((MatIn.aux_mem (hs (by omega))).smul _).hermitian
    · exact MatIn.zero
  · apply MatIn.add
    · split
      · have h := MatIn.aux_mem (hs (by omega))
        rw [siteThree,sq]
        exact ((h.mul h).smul _).hermitian
      · exact MatIn.zero
    · split
      · exact ((MatIn.aux_mem (hh (by omega))).smul _).hermitian
      · exact MatIn.zero
  · exact MatIn.zero

omit [NeZero L] in
theorem supported_first : Supported c (first c U) :=
  fun a l r k _ hr => left_mem (read c a) U l r k hr

variable {c} {X Y : Family L A}

omit [NeZero L] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] in
theorem congr_close (k : ℕ) (h : ∀ a, X a 0 L k = Y a 0 L k) : close X k = close Y k :=
  sum_congr rfl fun a _ => congrArg Matrix.trace (h a)

omit [NeZero L] [StarModule ℂ A] in
theorem cancel_suffix (c : Fin L → Spin → A) (X : Family L A) (k : ℕ) :
    close (times (times X (tiled c U)) (tile c U)) k =
      close (times X (tiled c U)) k - close X k := by
  rw [close_assoc,← close_sub]
  refine congr_close k fun a => ?_
  have he (m : ℕ) (hm : m ≤ L) (i : ℕ) : (tiled c U a ⋆ᵢ tile c U a) m L i =
      tiled c U a m L i - δ m L i := by
    have h := last_tile_all (read c a) U (range L) hm i
    rw [inverse,sub_right,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,right_id _ hm] at h
    rw [← h,show tiled c U a = rebuild (read c a) U (range L) from rfl,sub_sub_cancel]
    rfl
  change (X a ⋆ᵢ (tiled c U a ⋆ᵢ tile c U a)) 0 L k = (X a ⋆ᵢ tiled c U a) 0 L k - X a 0 L k
  conv_rhs => rhs; rw [← right_id (X a) (Nat.zero_le L) k]
  rw [← Pi.sub_apply,← Pi.sub_apply,← Pi.sub_apply,← sub_right]
  refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
  rw [he m (mem_Icc.mp hm).2]
  rfl

omit [NeZero L] [StarModule ℂ A] in
theorem cancel_inside (c : Fin L → Spin → A) (X : Family L A) (k : ℕ) :
    close (times (times X (tile c U)) (tiled c U)) k =
      close (times X (tiled c U)) k - close X k := by
  rw [close_assoc,← close_sub]
  refine congr_close k fun a => ?_
  have he (m : ℕ) (hm : m ≤ L) (i : ℕ) : (tile c U a ⋆ᵢ tiled c U a) m L i =
      tiled c U a m L i - δ m L i := by
    have h := first_tile (read c a) U (range L) hm i
    rw [inverse,sub_left,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,left_id _ hm] at h
    rw [← h,show tiled c U a = rebuild (read c a) U (range L) from rfl,sub_sub_cancel]
    rfl
  change (X a ⋆ᵢ (tile c U a ⋆ᵢ tiled c U a)) 0 L k = (X a ⋆ᵢ tiled c U a) 0 L k - X a 0 L k
  conv_rhs => rhs; rw [← right_id (X a) (Nat.zero_le L) k]
  rw [← Pi.sub_apply,← Pi.sub_apply,← Pi.sub_apply,← sub_right]
  refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
  rw [he m (mem_Icc.mp hm).2]
  rfl

/-- Left and right endpoint insertions vanish after closing the interval.
No lower bound on the number of tiles is required apart from `2 < L`. -/
theorem correction (hc : CAR c) (hL : 2 < L) (X : Family L A) (k : ℕ) :
    close (times (X - first c U - last c U + times (tile c U) (first c U) +
      times (last c U) (tile c U)) (tiled c U)) k =
    close (times X (tiled c U)) k := by
  have he : close (times (times (tile c U) (first c U)) (tiled c U)) k =
      close (times (first c U) (tiled c U)) k - close (first c U) k := by
    rw [close_assoc,cyclic hc (coherent_tile c U) ((coherent_first c U).times (coherent_tiled c U))
      (supported_tile c U) ((supported_first c U).times (supported_tiled c U))]
    exact cancel_suffix U c (first c U) k
  have h₁ : close (first c U) k = 0 := by
    apply sum_eq_zero
    intro a _
    rcases k with _|_|_|_|k <;> simp [first,left,show L ≠ 1 by omega,show L ≠ 2 by omega]
  have h₂ : close (last c U) k = 0 := by
    apply sum_eq_zero
    intro a _
    rcases k with _|_|_|_|k <;> simp [last,right,show L ≠ 1 by omega,show L ≠ 2 by omega]
  have ha (P Q : Family L A) : times (P+Q) (tiled c U) =
      times P (tiled c U) + times Q (tiled c U) := funext fun _ => add_left .. 
  have hs (P Q : Family L A) : times (P-Q) (tiled c U) =
      times P (tiled c U) - times Q (tiled c U) := funext fun _ => sub_left ..
  rw [ha,ha,hs,hs,close_add,close_add,close_sub,close_sub,he,cancel_inside,h₁,h₂]
  abel

end Hubbard.RingSeries
