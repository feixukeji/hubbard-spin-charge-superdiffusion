module

public import Hubbard.RingOrderedWord
public import Hubbard.RingOpenError

/-!
# Position-free descriptions of the terms in the trace expansion

A row corresponds either to one scalar spin or to a trace. A trace
letter records the entering and leaving auxiliary indices. Rows are
numbered in decreasing order, without any restriction between rows.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.RingSeries
open Line RingMarked RingPlace Fock Finset

structure Piece where
  row : ℕ
  width : ℕ
  deg : ℕ
  aux : Option (Fin 2 × Fin 2)
  deriving DecidableEq

def Piece.value (p : Model) (n : ℕ) [NeZero n] (v : Piece) : Chain.Space (2*n) :=
  match v.aux with
  | none => Gaussian.spinAt n 0
  | some (i,j) => localEntry p n false v.width v.deg i j

def Piece.Valid (v : Piece) : Prop :=
  1 ≤ v.deg ∧ v.deg ≤ 3 ∧ 1 ≤ v.width ∧ v.width ≤ v.deg ∧ (v.aux = none → v.deg = 1)

def spinPiece (r : ℕ) : Piece := ⟨r,1,1,none⟩

def entryPiece (r w d : ℕ) (i j : Fin 2) : Piece := ⟨r,w,d,some (i,j)⟩

abbrev Shape := List Piece

def rows (s : Shape) (i : Fin s.length) := (s.get i).row
def widths (s : Shape) (i : Fin s.length) := (s.get i).width
def degrees (s : Shape) (i : Fin s.length) := (s.get i).deg
def entries (p : Model) (n : ℕ) [NeZero n] (s : Shape) (i : Fin s.length) :=
  (s.get i).value p n

def size (s : Shape) := (s.map Piece.deg).sum
def WellFormed (s : Shape) := ∀ v ∈ s, v.Valid
def Below (s : Shape) (r : ℕ) := ∀ v ∈ s, v.row < r
def AtRow (s : Shape) (r : ℕ) := ∀ v ∈ s, v.row = r

theorem size_eq (s : Shape) : ∑ i, degrees s i = size s := by
  induction s with
  | nil => simp [size]
  | cons v s ih =>
    exact (Fin.sum_univ_succ (n := s.length) (degrees (v::s))).trans
      (congrArg (v.deg + ·) ih)

theorem length_le_size {s : Shape} (h : WellFormed s) : s.length ≤ size s := by
  rw [← size_eq]
  have hd (i : Fin s.length) (_ : i ∈ univ) : 1 ≤ degrees s i := (h _ (List.get_mem s _)).1
  simpa using sum_le_sum hd

variable (p : Model) {n : ℕ} [NeZero n]

theorem Piece.letter (hh : p.h = 0) (hn : 6 ≤ n) {v : Piece} (hv : v.Valid) :
    Letter p (bound p) false v.deg (v.value p n) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hv
  rw [Piece.value]
  split
  · next h => rw [h₅ h]; exact spin_letter p hh
  · exact entry_letter p hh hn (k := v.deg)
      (mem_filter.mpr ⟨mem_orders.mpr (by omega),by simp⟩) (mem_range.mpr (by omega)) _ _

def sumShape (p : Model) (n : ℕ) [NeZero n] (s : Shape) : Chain.Space (2*n) :=
  rowWord (rows s) (widths s) (degrees s) (entries p n s)

def approxShape (p : Model) (n : ℕ) [NeZero n] (b : Bool) (s : Shape) :=
  leadingValue (rows s) (degrees s) (RingPlace.weight p (rows s) (entries p n s)) b

theorem shape_error (hh : p.h = 0) (hn : 6 ≤ n) (b : Bool) {s : Shape}
    (hs : WellFormed s) (hd : 0 < size s) :
    ‖observe p b (sumShape p n s) - approxShape p n b s‖ ≤
      RingPlace.errorCost p (bound p) s.length (size s) * ((2*n:ℕ):ℝ)^(-1/2:ℝ) := by
  have hv (i : Fin s.length) := hs _ (List.get_mem s i)
  rw [← size_eq] at hd ⊢
  refine ordered_word p hn (two_le_bound p) b (t := fun _ => false)
    (fun i => Piece.letter p hh hn (hv i)) hd ?_ ?_
  · intro i hi
    obtain ⟨_,_,ha,hb,_⟩ := hv i
    unfold widths
    unfold degrees at hi
    omega
  · intro i
    obtain ⟨_,ha,_,hb,_⟩ := hv i
    unfold widths
    omega

theorem sumShape_nil : sumShape p n [] = 1 := by
  have hh (f : Fin 0 → Fin (2*n)) : Fits (rows []) (widths []) f :=
    ⟨fun i => i.elim0,fun i => i.elim0⟩
  simp [sumShape,rowWord,weighted,word,mask,hh,scale]

end Hubbard.RingSeries
