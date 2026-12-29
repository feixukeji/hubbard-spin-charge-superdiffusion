module

public import Hubbard.RingTileShiftAction
public import Hubbard.AuxReversal
public import Hubbard.LineRingWindowFamily

/-!
# Translation and support of physical ring tiles

Changing the readout origin is exactly the physical shift of each entry.
Consequently the fourth-order residual is centred at every origin. On an
even ring the shift by half the length takes the first six sites into the
centred box used for the ring estimates.
-/

@[expose] public section
noncomputable section
open scoped Fin.CommRing
namespace Hubbard.RingSeries
open Fock CARTrace AuxTile AuxRebuild AuxConvolution
open Line (Model ringShift ringExpect ringShift_expect pos addSite box mem_box)

variable {L : ℕ} [NeZero L] (a : Fin L) (U μ : ℝ)

theorem ringShift_W' (l r k : ℕ) (i j : Fin 2) :
    ringShift a (W' annihilator U (Finset.range L) l r k i j) =
      W' (read annihilator a) U (Finset.range L) l r k i j :=
  congrArg (fun X => X i j) (TileShift.block_W' a U (Finset.range L) l r k)

theorem ringShift_rebuild (l r k : ℕ) (i j : Fin 2) :
    ringShift a (rebuild annihilator U (Finset.range L) l r k i j) =
      rebuild (read annihilator a) U (Finset.range L) l r k i j :=
  congrArg (fun X => X i j) (TileShift.block_rebuild a U (Finset.range L) l r k)

theorem ringShift_residual (l r k : ℕ) (i j : Fin 2) :
    ringShift a (residual annihilator U μ l r k i j) =
      residual (read annihilator a) U μ l r k i j :=
  congrArg (fun X => X i j) (TileShift.block_residual a U μ l r k)

theorem residual_read_expect_zero (p : Model) (hh : p.h = 0) {l r : ℕ}
    (hl : l ≤ r) (hr : r ≤ L) (i j : Fin 2) :
    ringExpect p (residual (read annihilator a) p.U p.μ l r 4 i j) = 0 := by
  rw [← ringShift_residual, ringShift_expect]
  exact AuxReversal.residual_expect_zero p hh (NeZero.pos L) hl hr i j

/-- The zero extension of the endpoint sequences also permits arbitrary
natural-number bounds in the formal interval convolution. -/
theorem residual_read_expect_zero_all (p : Model) (hh : p.h = 0) (l r : ℕ) (i j : Fin 2) :
    ringExpect p (residual (read annihilator a) p.U p.μ l r 4 i j) = 0 := by
  rw [← ringShift_residual, ringShift_expect]
  apply AuxReversal.expect_zero_of_odd p hh
    (AuxReversal.residual_fixed annihilator p.U p.μ (car_chain L) l r 4).fixed
  simpa only [show (-1 : ℂ)^(4+1) = -1 by norm_num, neg_one_smul] using
    AuxReversal.graded_residual (L := L) p.U p.μ l r 4

variable {n l r R : ℕ} [NeZero n]

theorem ringShift_localAlg_mem (hn : R ≤ n) (hr : r ≤ R) {X : Chain.Space (2*n)}
    (hx : X ∈ localAlg annihilator l r) :
    ringShift (n : Fin (2*n)) X ∈
      evenAlg annihilator {i | pos (addSite (2*n) i) ∈ box R} := by
  refine Line.RingWindow.shift_support _ (S := (sites (2*n) l r : Set (Fin (2*n)))) ?_ hx
  intro i hi
  have hit : i.val < r := (Finset.mem_filter.mp hi).2.2
  have he : i + (n : Fin (2*n)) = Line.RingWindow.place n (i.val : ℤ) := by
    rw [Line.RingWindow.place, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
      Fin.cast_val_eq_self]
  change pos (addSite (2*n) (i + (n : Fin (2*n)))) ∈ box R
  rw [he, Line.RingWindow.place_pos (Line.RingWindow.mem_offsets.mpr (by omega)), mem_box]
  omega

theorem ringShift_W'_mem (hn : 6 ≤ n) (_hl : l ≤ r) (hr : r ≤ 6) (k : ℕ) (i j : Fin 2) :
    ringShift (n : Fin (2*n)) (W' annihilator U (Finset.range (2*n)) l r k i j) ∈
      evenAlg annihilator {x | pos (addSite (2*n) x) ∈ box 6} :=
  ringShift_localAlg_mem hn hr (W'_mem annihilator U (Finset.range (2*n)) l r k i j)

theorem ringShift_residual_mem (hn : 6 ≤ n) (_hl : l ≤ r) (hr : r ≤ 6) (k : ℕ) (i j : Fin 2) :
    ringShift (n : Fin (2*n)) (residual annihilator U μ l r k i j) ∈
      evenAlg annihilator {x | pos (addSite (2*n) x) ∈ box 6} :=
  ringShift_localAlg_mem hn hr
    ((AuxReversal.residual_fixed annihilator U μ (car_chain (2*n)) l r k).mem i j)

theorem read_zero_eq (c : Fin L → Spin → Chain.Space L) : read c 0 = c := by
  funext i
  rw [read, add_zero]

theorem ringShift_tile_zero_mem (hn : 6 ≤ n) (hl : l ≤ r) (hr : r ≤ 6) (k : ℕ) (i j : Fin 2) :
    ringShift (n : Fin (2*n)) (tile annihilator U 0 l r k i j) ∈
      evenAlg annihilator {x | pos (addSite (2*n) x) ∈ box 6} := by
  rw [tile, read_zero_eq]
  exact ringShift_W'_mem U hn hl hr k i j

theorem ringShift_residual_zero_mem (hn : 6 ≤ n) (hl : l ≤ r) (hr : r ≤ 6)
    (k : ℕ) (i j : Fin 2) :
    ringShift (n : Fin (2*n)) (residual (read annihilator 0) U μ l r k i j) ∈
      evenAlg annihilator {x | pos (addSite (2*n) x) ∈ box 6} := by
  rw [read_zero_eq]
  exact ringShift_residual_mem U μ hn hl hr k i j

end Hubbard.RingSeries
