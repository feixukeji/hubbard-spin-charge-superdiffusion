module

public import Hubbard.RingHistory
public import Hubbard.RingLocalGenerator
public import Hubbard.RingCrossGenerator

/-!
# Degree counters for the time-ordered product

Each auxiliary state is augmented with its accumulated Taylor degree.
The scalar source uses the identity on the auxiliary state and advances
the counter once for every spin insertion. Its final degree will be one.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Finset Line

abbrev Level (K : ℕ) := Fin (K+1) × Fin 2
abbrev Program (ι : Type) := ι → ι → Multiset Shape

def runs {ι : Type} [Fintype ι] [DecidableEq ι] (M : Program ι) (x y : ι) :
    (P : ℕ) → Multiset (History P)
  | 0 => if x = y then {fun _ => []} else 0
  | P+1 => each univ fun u =>
      (M x u).bind fun s => (runs M u y P).map (Fin.cons s)

def choices (scalar : Bool) (r d : ℕ) (i j : Fin 2) : Multiset Shape :=
  if scalar then
    if i = j ∧ d ≤ 1 then {List.replicate d (spinPiece r)} else 0
  else paths r d i j

def counter (K : ℕ) (scalar : Bool) (r : ℕ) : Program (Level K) :=
  fun x y => if x.1 ≤ y.1 then choices scalar r (y.1.val-x.1.val) x.2 y.2 else 0

def together {ι : Type} {k : ℕ} (M : Fin k → Program ι) : Program (Fin k → ι) :=
  fun x y => (List.ofFn fun i => M i (x i) (y i)).foldr joinShapes {[]}

def layers {k P : ℕ} (T : Fin k → Multiset (History P)) : Multiset (History P) :=
  (List.ofFn T).foldr pile {fun _ => []}

def localStep (p : Model) (n : ℕ) [NeZero n] (b : Bool) (s : Shape) :=
  (susceptibility p .spin : ℂ)⁻¹ * blockEntry p n b s

def transfer {ι : Type} (M : Program ι) (p : Model) (n : ℕ) [NeZero n] (b : Bool) :
    Matrix ι ι ℂ := Matrix.of fun x y => ((M x y).map (localStep p n b)).sum

def diagSlot (scalar : Bool) (i j : Fin 2) : RingCrossGenerator.α :=
  if scalar then none else some (i,j)

def vectorEntry (scalar : Bool) (i j : Fin 2) (a : Axis) : ℂ :=
  if scalar ∧ i ≠ j then 0 else RingCrossGenerator.c (diagSlot scalar i j) a

def noise (K : ℕ) (scalar : Bool) (a : Fin 3) : Matrix (Level K) (Level K) ℂ :=
  Matrix.of fun x y =>
    if x.1.val + 1 = y.1.val then
      vectorEntry scalar x.2 y.2 (if a = 0 then .x else if a = 1 then .y else .z)
    else 0

def drift (K : ℕ) (scalar : Bool) (p : Model) (b : Bool) : Matrix (Level K) (Level K) ℂ :=
  Matrix.of fun x y =>
    if scalar = false ∧ x.1.val + 2 = y.1.val then
      RingLocalGenerator.target p b x.2 y.2
    else 0

end Hubbard.RingSeries
