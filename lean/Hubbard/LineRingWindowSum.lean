module

public import Hubbard.LineRingWindowBonds

/-!
# Coordinates, radial distances and exact finite ring sums

The distance from the center is computed using the centered representative
in [-n,n). Shifting the starting point by y changes this distance by at
most |y|, including when the shift wraps around the seam.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Fin.CommRing Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingWindow
open Fock CARTrace Thermal ExpLocality

variable {L n : ℕ} {V : Type*} [AddCommMonoid V] {x : ℤ}

theorem mem_ringBonds [NeZero L] (e : Fin L × Fin L) :
    e ∈ Chain.ringBonds L ↔ e.2 = e.1 + 1 := by
  cases L with
  | zero => exact Fin.elim0 e.1
  | succ k =>
    simp only [Chain.ringBonds,Finset.mem_filter,Finset.mem_univ,true_and,
      Fin.ext_iff,Fin.val_add_one,Fin.val_last]
    split <;> omega

theorem sum_ringBonds [NeZero L] (F : Fin L × Fin L → V) :
    ∑ e ∈ Chain.ringBonds L, F e = ∑ i, F (i,i+1) := by
  refine Finset.sum_bij' (fun e _ => e.1) (fun i _ => (i,i+1))
    (fun _ _ => Finset.mem_univ _) (fun i _ => (mem_ringBonds _).mpr rfl)
    (fun e h => Prod.ext rfl ((mem_ringBonds e).mp h).symm) (fun _ _ => rfl) ?_
  exact fun e h => congrArg F (Prod.ext rfl ((mem_ringBonds e).mp h))

variable [NeZero n]

theorem place_add (x y : ℤ) : place n (x+y) = place n x + (y : Fin (2*n)) := by
  simp only [place,Int.cast_add,Int.cast_natCast]
  abel

theorem place_succ (x : ℤ) : place n (x+1) = place n x + 1 := by
  rw [place_add,Int.cast_one]

theorem place_period (x : ℤ) : place n (x + (2*n:ℕ)) = place n x := by
  rw [place_add,Int.cast_natCast,Fin.natCast_self,add_zero]

theorem place_period_sub (x : ℤ) : place n (x - (2*n:ℕ)) = place n x := by
  rw [← place_period (n := n) (x - (2*n:ℕ)),sub_add_cancel]

omit [NeZero n] in
theorem pos_mem_offsets (i : Fin (2*n)) : pos (addSite (2*n) i) ∈ offsets n := by
  rw [mem_offsets]
  change -(n:ℤ) ≤ (i.val:ℤ)-n ∧ (i.val:ℤ)-n < n
  omega

theorem place_of_pos (i : Fin (2*n)) : place n (pos (addSite (2*n) i)) = i := by
  have h := place_pos (pos_mem_offsets i)
  apply (addSite (2*n)).injective
  unfold pos at h
  exact Fin.ext (Int.ofNat_inj.mp (sub_left_inj.mp h))

theorem sum_place (F : Fin (2*n) → V) :
    ∑ x ∈ offsets n, F (place n x) = ∑ i, F i :=
  Finset.sum_bij' (fun x _ => place n x) (fun i _ => pos (addSite (2*n) i))
    (fun _ _ => Finset.mem_univ _) (fun i _ => pos_mem_offsets i) (fun _ h => place_pos h)
    (fun i _ => place_of_pos i) (fun _ _ => rfl)

theorem sum_cast (F : Fin (2*n) → V) :
    ∑ x ∈ offsets n, F (x : Fin (2*n)) = ∑ i, F i := by
  have h := sum_place (n := n) (fun i => F (i-(n : Fin (2*n))))
  refine Eq.trans ?_ ((Equiv.subRight (n : Fin (2*n))).sum_comp F)
  simpa only [place,Int.cast_add,Int.cast_natCast,add_sub_cancel_right] using! h

theorem place_abs {R : ℕ} {y : ℤ} (hx : x ∈ offsets n) (hy : y.natAbs ≤ R) :
    x.natAbs ≤ (pos (addSite (2*n) (place n (x+y)))).natAbs + R ∧
    (pos (addSite (2*n) (place n (x+y)))).natAbs ≤ x.natAbs + R := by
  rw [mem_offsets] at hx
  have hr := mem_offsets.mp (pos_mem_offsets (place n (x+y)))
  by_cases h : n ≤ R
  · omega
  by_cases hl : x+y < -(n:ℤ)
  · rw [← place_period (n := n) (x+y),place_pos (mem_offsets.mpr (by omega))]
    omega
  by_cases hu : x+y < (n:ℤ)
  · rw [place_pos (mem_offsets.mpr (by omega))]
    omega
  · rw [← place_period_sub (n := n) (x+y),place_pos (mem_offsets.mpr (by omega))]
    omega

theorem total_eq (q : Channel) : total q n = ∑ x ∈ offsets n, bond q n x := by
  rw [total,sum_ringBonds,← sum_place]
  simp only [bond,place_succ]

end Hubbard.Line.RingWindow
