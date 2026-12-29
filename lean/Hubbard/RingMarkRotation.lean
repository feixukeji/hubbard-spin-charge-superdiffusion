module

public import Hubbard.RingMarkedTile
public import Hubbard.AuxReversalLocal

/-!
# Moving the distinguished site past a differentiated interval

The two possible locations of the marked site, inside the insertion or
elsewhere in the tiling, sum to exactly the length of the ring.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Finset AuxConvolution AuxRebuild AuxTile AuxEndpoint AuxEnds AuxReversal
open scoped Fin.CommRing

variable {L : ℕ} [NeZero L] {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  (c : Fin L → Spin → A) (U μ : ℝ)

def ins : Family L A := fun a => raw (read c a) U μ
def diff : Family L A := fun a => internal (read c a) U μ
def invTiles : Family L A := fun a => inverse (read c a) U (range L)
def correctedIns : Family L A := fun a => residual (read c a) U μ

theorem coherent_invTiles : Coherent (invTiles c U) := by
  intro a l n hn
  funext k
  have ht := coherent_tile c U a l n hn
  unfold tile at ht
  simp only [invTiles,inverse,Pi.sub_apply,ht,δ]
  split_ifs <;> first | rfl | exfalso; omega

theorem coherent_diff : Coherent (diff c U μ) := by
  intro a l n hn
  funext k
  have ht := coherent_tiled c U a l n hn
  unfold tiled at ht
  unfold diff internal
  rw [ht]
  cases n with
  | zero =>
    rw [rebuild_empty _ _ _ le_rfl]
    split <;> simp [AuxInsertion.deriv_unit]
  | succ n =>
    rw [ham_slice (read c a) U μ hn,slice_read]
    have h := ham_slice (read c (a+l)) U μ (l := 0) (n := n) (by omega)
    exact congrArg (fun K => matrixDeriv K (rebuild (read c (a+l)) U (range L) 0 (n+1) k))
      (by simpa only [zero_add] using h.symm)

variable [StarModule ℂ A] {c}

omit [NeZero L] in
theorem supported_invTiles (c : Fin L → Spin → A) : Supported c (invTiles c U) :=
  fun a l r k _ _ => (inverse_fixed (read c a) U (range L) l r k).mem

theorem supported_diff (hc : CAR c) : Supported c (diff c U μ) :=
  fun a l r k _ _ => (internal_fixed (read c a) U μ (read_car hc a) l r k).mem

theorem corrected_close (hc : CAR c) (hl : 2 < L) (k : ℕ) :
    close (times (correctedIns c U μ) (tiled c U)) k =
      close (times (ins c U μ) (tiled c U)) k :=
  correction U hc hl (ins c U μ) k

theorem rotate_mark (hc : CAR c) (k : ℕ) :
    close (times (fun a => mark (tile c U a)) (diff c U μ)) k =
      close (times (ins c U μ) (fun a => mark (tiled c U a))) k := by
  let P : Family L A := times (fun a => mark (tile c U a)) (tiled c U)
  let Q : Family L A := times (invTiles c U) (diff c U μ)
  have hp : Coherent P := (coherent_tile c U).mark.times (coherent_tiled c U)
  have hq : Coherent Q := (coherent_invTiles c U).times (coherent_diff c U μ)
  have hp' : Supported c P := (supported_tile c U).mark.times (supported_tiled c U)
  have hq' : Supported c Q := (supported_invTiles U c).times (supported_diff U μ hc)
  refine Eq.trans (b := close (times P Q) k) (congr_close k fun a =>
    (internal_remove (read c a) U μ 0 L k).symm) ?_
  rw [cyclic hc hp hq hp' hq']
  calc
    _ = close (times (times (ins c U μ) (tiled c U)) P) k := by
      refine congr_close k fun a => ?_
      change (Q a ⋆ᵢ P a) 0 L k = ((ins c U μ a ⋆ᵢ tiled c U a) ⋆ᵢ P a) 0 L k
      refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
      exact congrArg (· * P a m L (k-i)) (raw_restore (read c a) U μ (mem_Icc.mp hm).1 i).symm
    _ = _ := by
      rw [close_assoc]
      refine congr_close k fun a => ?_
      change (ins c U μ a ⋆ᵢ (tiled c U a ⋆ᵢ P a)) 0 L k =
        (ins c U μ a ⋆ᵢ mark (tiled c U a)) 0 L k
      refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
      have ht := mark_tiled (read c a) U (mem_Icc.mp hm).2 (k-i)
      rw [AuxInsertion.assoc_all] at ht
      exact congrArg (ins c U μ a 0 m i * ·) ht.symm

theorem count_mark (hc : CAR c) (hL : 2 < L) (k : ℕ) :
    close (times (fun a => mark (ins c U μ a)) (tiled c U)) k +
      close (times (fun a => mark (tile c U a)) (diff c U μ)) k =
      L • close (times (correctedIns c U μ) (tiled c U)) k := by
  rw [corrected_close U μ hc hL,rotate_mark U μ hc,← close_add,← close_mark]
  exact congrArg (fun f => close f k)
    (funext fun a => (mark_product (ins c U μ a) (tiled c U a)).symm)

end Hubbard.RingSeries
