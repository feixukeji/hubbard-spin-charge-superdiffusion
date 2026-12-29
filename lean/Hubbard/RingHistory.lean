module

public import Hubbard.RingPathEstimate
public import Hubbard.RingEventError

/-!
# Time-labelled rows of a trace product

A history records, at each ordered block time, the list of letters
in the original physical multiplication order. Empty blocks are allowed
during concatenation; a completed history contributes only in degree two
at each time.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open Line RingPlace RingMarked Finset
variable {P : ℕ}

abbrev History (P : ℕ) := Fin P → Shape

def column (s : Shape) (g : Fin s.length → Fin P) (b : Fin P) : Shape :=
  ((group g b).sort (· ≤ ·)).map s.get

open Classical in
def histories (P : ℕ) (s : Shape) : Multiset (History P) :=
  (univ.filter fun g : Fin s.length → Fin P => Ordered (rows s) g).val.map (column s)

def pile (X Y : Multiset (History P)) : Multiset (History P) :=
  X.bind fun x => Y.map fun y => fun b => x b ++ y b

def pathTimes (r k : ℕ) (i j : Fin 2) : (P : ℕ) → Multiset (History P)
  | 0 => if k = 0 ∧ i = j then {fun _ => []} else 0
  | P+1 =>
    each (range (k+1)) fun d => each univ fun u =>
      (paths r d i u).bind fun s => (pathTimes r (k-d) u j P).map (Fin.cons s)

def timeTraces (r k P : ℕ) := each univ (fun i => pathTimes r k i i P)

def timeProduct (P : ℕ) : List ℕ → Multiset (History P)
  | [] => {fun _ => []}
  | k::s => pile (timeTraces s.length k P) (timeProduct P s)

def timeShapes (P : ℕ) (s : List ℕ) : ℕ → Multiset (History P)
  | 0 => timeProduct P s
  | u+1 => pile (histories P [spinPiece (s.length+u)]) (timeShapes P s u)

variable (p : Model) (n : ℕ) [NeZero n]

def twoPoint (p : Model) (n : ℕ) [NeZero n] (b : Bool) (v w : Piece) :=
  ∑ x : Fin (2*n), if v.row = w.row → 0 < RingMixed.coord x then
    observe p b (v.value p n * ringShift x (w.value p n)) else 0

def localWeight (p : Model) (n : ℕ) [NeZero n] (b : Bool) : Shape → ℂ
  | [v] => observe p b (v.value p n)
  | [v,w] => twoPoint p n b v w
  | _ => 0

def blockEntry (p : Model) (n : ℕ) [NeZero n] (b : Bool) (s : Shape) : ℂ :=
  if size s = 2 then localWeight p n b s else 0

def historyValue (F : Bool → Shape → ℂ) (b : Bool) (h : History P) :=
  RingEvent.coef b (fun c j => F c (h j))

end Hubbard.RingSeries
