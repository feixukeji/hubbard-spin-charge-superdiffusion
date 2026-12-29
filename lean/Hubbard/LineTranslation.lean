module

public import Hubbard.LineRep
public import Hubbard.LineWindow

/-!
# Integer translations in the finite-volume CAR representations

Translation by `a` embeds the radius-`n` box into the radius-`n + |a|` box.
Comparison is only made for the same finite collection of interaction terms
and its translate. The extra, independent sites do not affect normalised
expectations, as proved by uniqueness of the CAR trace.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open Fock CARTrace

variable {n : ℕ} {a x y : ℤ} {X X' Y Y' : Family}

theorem box_add (a : ℤ) (hx : x ∈ box n) : x+a ∈ box (n+a.natAbs) := by
  rw [mem_box] at hx ⊢
  omega

def shiftEmb (n : ℕ) (a : ℤ) : Fin (2*n+1) ↪ Fin (2*(n+a.natAbs)+1) where
  toFun k := site (n+a.natAbs) (pos k+a)
  inj' := fun i j h => pos_injective (add_right_cancel
    (site_inj (box_add a (pos_mem i)) (box_add a (pos_mem j)) h))

theorem shiftEmb_site (a : ℤ) (hx : x ∈ box n) :
    shiftEmb n a (site n x) = site (n+a.natAbs) (x+a) := by
  change site _ (pos (site n x) + a) = _
  rw [pos_site hx]

abbrev ShiftMatch (a : ℤ) (n : ℕ) (U : Mat n) (V : Mat (n+a.natAbs)) :=
  Matches annihilator (fun k => annihilator (shiftEmb n a k)) Set.univ U V

theorem shiftMatch_gen (a : ℤ) (hx : x ∈ box n) (s : Spin) :
    ShiftMatch a n (annihilator (site n x) s) (annihilator (site (n+a.natAbs) (x+a)) s) := by
  rw [← shiftEmb_site a hx]
  exact Matches.gen (Set.mem_univ _) s

/-- A relation on representatives: the two local expressions match in all
sufficiently large boxes, up to one fixed integer translation. -/
def Translates (a : ℤ) (X Y : Family) : Prop :=
  ∀ᶠ n in atTop, ShiftMatch a n (X n) (Y (n+a.natAbs))

namespace Translates

theorem zero (a : ℤ) : Translates a 0 0 := Eventually.of_forall fun _ => Matches.zero
theorem one (a : ℤ) : Translates a 1 1 := Eventually.of_forall fun _ => Matches.one

theorem destroy (a x : ℤ) (s : Spin) :
    Translates a (Line.destroy x s) (Line.destroy (x+a) s) :=
  (eventually_ge_atTop x.natAbs).mono fun _ hn =>
    shiftMatch_gen a (box_mono hn (mem_box_natAbs _)) s

theorem add (h : Translates a X Y) (h' : Translates a X' Y') :
    Translates a (X+X') (Y+Y') :=
  (h.and h').mono fun _ p => p.1.add p.2

theorem mul (h : Translates a X Y) (h' : Translates a X' Y') :
    Translates a (X*X') (Y*Y') :=
  (h.and h').mono fun _ p => p.1.mul p.2

theorem neg (h : Translates a X Y) : Translates a (-X) (-Y) :=
  h.mono fun _ p => p.neg

theorem sub (h : Translates a X Y) (h' : Translates a X' Y') :
    Translates a (X-X') (Y-Y') :=
  (h.and h').mono fun _ p => p.1.sub p.2

theorem smul (h : Translates a X Y) (z : ℂ) : Translates a (z • X) (z • Y) :=
  h.mono fun _ p => p.smul z

theorem adjoint (h : Translates a X Y) : Translates a (star X) (star Y) :=
  h.mono fun _ p => p.star

theorem exp (h : Translates a X Y) :
    Translates a (fun n => NormedSpace.exp (X n)) (fun n => NormedSpace.exp (Y n)) :=
  h.mono fun _ p => p.exp

theorem norm_eq (h : Translates a X Y) (hx : Local X) (hy : Local Y) :
    normLimit X = normLimit Y := by
  have hY := hy.quasi.tendsto_norm.comp (tendsto_add_atTop_nat a.natAbs)
  exact tendsto_nhds_unique (hx.quasi.tendsto_norm.congr' (h.mono fun n hn =>
    hn.norm_eq (car_chain _) ((car_chain _).reindex (shiftEmb n a)))) hY

theorem dens (a x : ℤ) (q : Channel) :
    Translates a (fun n => Line.dens n q x) (fun n => Line.dens n q (x+a)) := by
  have p (s : Spin) := (destroy a x s).adjoint.mul (destroy a x s)
  cases q
  · exact ((p .up).sub (p .down)).smul (1/2)
  · exact (((p .up).add (p .down)).sub (one a)).smul (1/2)

end Translates

end Hubbard.Line
