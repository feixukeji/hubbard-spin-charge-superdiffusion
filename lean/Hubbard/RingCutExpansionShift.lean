module

public import Hubbard.RingFixedCut
public import Hubbard.RingMonomial

/-!
# Physical translations of the fixed-cut discrepancy

The complete cyclic coefficient is invariant under a change of origin.
The open coefficient singles out the cut before site zero. Translating
the difference moves the origins of the crossing tiles and their suffixes
by the same amount.
-/

@[expose] public section
noncomputable section
open scoped Fin.CommRing
namespace Hubbard.RingSeries
open AuxConvolution AuxTile AuxRebuild Line Line.RingMarked Fock Finset

section Translation
variable {L : ℕ} [NeZero L] (U : ℝ)

theorem shift_tile_entry (a b : Fin L) (l r k : ℕ) (i j : Fin 2) :
    ringShift a (tile annihilator U b l r k i j) =
      tile annihilator U (b+a) l r k i j := by
  rw [tile,← ringShift_W',tile,← ringShift_W',← ringShift_add,add_comm a b]

theorem shift_tiled_entry (a b : Fin L) (l r k : ℕ) (i j : Fin 2) :
    ringShift a (tiled annihilator U b l r k i j) =
      tiled annihilator U (b+a) l r k i j := by
  rw [tiled,← ringShift_rebuild,tiled,← ringShift_rebuild,← ringShift_add,add_comm a b]

theorem shift_ringTrace (k : ℕ) (a : Fin L) :
    ringShift a (ringTrace (L := L) annihilator U k) = ringTrace annihilator U k := by
  let F := fun b : Fin L => Matrix.trace
    (times (fun x => mark (tile annihilator U x)) (tiled annihilator U) b 0 L k)
  change ringShift a ((L:ℂ)⁻¹ • ∑ b, F b) = (L:ℂ)⁻¹ • ∑ b, F b
  rw [map_smul,map_sum]
  refine congrArg ((L:ℂ)⁻¹ • ·) (Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight a) F))
  refine sum_congr rfl fun b _ => ?_
  simp only [F,Equiv.coe_addRight,times,product,conv,mark,Matrix.trace,Matrix.diag_apply,
    Matrix.sum_apply,Matrix.mul_apply,Matrix.smul_apply,map_sum,map_mul,map_nsmul,
    shift_tile_entry,shift_tiled_entry]

end Translation

variable (p : Model) {n : ℕ} [NeZero n]

def openCoeff (p : Model) (n : ℕ) [NeZero n] (k : ℕ) : Chain.Space (2*n) :=
  scale n k • Matrix.trace (rebuild (L := 2*n) annihilator p.U (range (2*n)) 0 (2*n) k)

def cutError (p : Model) (n : ℕ) [NeZero n] (k : ℕ) : Chain.Space (2*n) :=
  traceCoeff p n k - openCoeff p n k

theorem shift_traceCoeff (k : ℕ) (a : Fin (2*n)) :
    ringShift a (traceCoeff p n k) = traceCoeff p n k := by
  rw [traceCoeff,map_smul,shift_ringTrace]

/-- At each translate, the discrepancy is exactly the sum over tiles
crossing that cut. The positive offset stays inside the tile. -/
theorem shift_cutError (hn : 6 ≤ n) (k : ℕ) (a : Fin (2*n)) :
    ringShift a (cutError p n k) = scale n k •
      (∑ w ∈ Icc (2:ℕ) 3, ∑ h ∈ Ico (1:ℕ) w, ∑ d ∈ Icc 2 (min k 3),
        Matrix.trace (tile annihilator p.U (-(h:Fin (2*n))+a) 0 w d *
          tiled annihilator p.U (-(h:Fin (2*n))+a) w (2*n) (k-d))) := by
  rw [cutError,traceCoeff,openCoeff,← smul_sub,
    ringTrace_fixed_cut p.U (car_chain (2*n)) (by omega),add_sub_cancel_left]
  simp only [map_smul,map_sum,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,map_mul,
    shift_tile_entry,shift_tiled_entry]

theorem sum_shift_cutError (hn : 6 ≤ n) (k : ℕ) :
    ∑ a : Fin (2*n), ringShift a (cutError p n k) =
      ∑ w ∈ Icc (2:ℕ) 3, ∑ h ∈ Ico (1:ℕ) w, ∑ d ∈ Icc 2 (min k 3),
        scale n k • ∑ a : Fin (2*n), Matrix.trace
          (tile annihilator p.U (-(h:Fin (2*n))+a) 0 w d *
            tiled annihilator p.U (-(h:Fin (2*n))+a) w (2*n) (k-d)) := by
  simp only [shift_cutError p hn,Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

end Hubbard.RingSeries
