module

public import Hubbard.RingCorrection
public import Hubbard.AuxInsertion

/-!
# The seam as a hopping term at a moving origin

The physical Hamiltonian on the labelled ring is the sum of the open
Hamiltonian read from any origin and the omitted edge. Under a nontrivial
rotation of the origin this edge becomes an ordinary internal join.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open AuxTile AuxEndpoint Finset
open scoped Fin.CommRing

variable {L : ℕ} [NeZero L] {A : Type*} [Ring A] [StarRing A]
  (c : Fin L → Spin → A)

def seam : A := -bond c ⟨L-1, by have := NeZero.pos L; omega⟩ 0

private theorem sum_ring_edges {V : Type*} [AddCommMonoid V] (f : Fin L → Fin L → V) :
    (∑ e ∈ Chain.ringBonds L, f e.1 e.2) = ∑ i, f i (i+1) := by
  have edge (e : Fin L × Fin L) : e ∈ Chain.ringBonds L ↔ e.2 = e.1 + 1 := by
    cases L with
    | zero => exact Fin.elim0 e.1
    | succ n =>
      simp only [Chain.ringBonds, mem_filter, mem_univ, true_and, Fin.ext_iff,
        Fin.val_add_one, Fin.val_last]
      split <;> omega
  symm
  refine sum_bij (fun i _ => (i,i+1)) (fun i _ => (edge _).mpr rfl)
    (fun _ _ _ _ h => congrArg Prod.fst h) ?_ (fun _ _ => rfl)
  exact fun e he => ⟨e.1, mem_univ _, Prod.ext rfl ((edge e).mp he).symm⟩

theorem seam_join (a : Fin L) {j : ℕ} (hj : 0 < j) (hL : j < L) :
    seam (read c a) = AuxInsertion.join (read c (a+j)) (L-j) := by
  have cast (i : ℕ) (hi : i < L) : (⟨i,hi⟩ : Fin L) = (i : Fin L) :=
    (Fin.cast_val_eq_self (⟨i,hi⟩ : Fin L)).symm
  have hx : ((L-j-1 : ℕ) : Fin L) + (a+j) = ((L-1 : ℕ) : Fin L) + a := by
    rw [add_comm a, ← add_assoc, ← Nat.cast_add, show L-j-1+j = L-1 by omega]
  have hy : ((L-j : ℕ) : Fin L) + (a+j) = a := by
    rw [add_comm a, ← add_assoc, ← Nat.cast_add, Nat.sub_add_cancel hL.le, Fin.natCast_self, zero_add]
  rw [seam, AuxInsertion.join, dite_eq_left (by omega)]
  simp only [bond, hop, read, cast, zero_add, hx, hy]

variable [Algebra ℂ A]

private theorem ring_read (a : Fin L) (U μ : ℝ) :
    hamiltonian (read c a) univ (Chain.ringBonds L) U μ 0 =
      hamiltonian c univ (Chain.ringBonds L) U μ 0 := by
  have shift (f : Fin L → A) : (∑ i, f (i+a)) = ∑ i, f i :=
    Equiv.sum_comp (Equiv.addRight a) f
  have hb : (∑ e ∈ Chain.ringBonds L, bond (read c a) e.1 e.2) =
      ∑ e ∈ Chain.ringBonds L, bond c e.1 e.2 := by
    rw [sum_ring_edges (bond (read c a)), sum_ring_edges (bond c)]
    refine Eq.trans ?_ (shift (fun i => bond c i (i+1)))
    refine sum_congr rfl fun i _ => ?_
    change bond c (i+a) (i+1+a) = bond c (i+a) (i+a+1)
    rw [add_right_comm i 1 a]
  have hv : (∑ i, interaction (read c a) i) = ∑ i, interaction c i := shift (interaction c)
  have hq : (∑ i, charge (read c a) i) = ∑ i, charge c i := shift (charge c)
  have hs : (∑ i, spinZ (read c a) i) = ∑ i, spinZ c i := shift (spinZ c)
  rw [hamiltonian, hamiltonian, hb, hv, hq, hs]

/-- Ring Hamiltonian as the internal open-chain generator plus the seam.
This change of coordinates does not require CAR. -/
theorem ham_seam (a : Fin L) (U μ : ℝ) :
    hamiltonian c univ (Chain.ringBonds L) U μ 0 =
      ham (read c a) U μ 0 L + seam (read c a) := by
  let x : Fin L := ⟨L-1, by have := NeZero.pos L; omega⟩
  have hx : x.val+1 = L := by have := NeZero.pos L; dsimp [x]; omega
  have hs : sites L 0 L = univ := by ext i; simp [sites]
  have hb : Chain.ringBonds L = insert (x,0) (bonds L (range L) 0 L) := by
    ext ⟨i,j⟩
    simp only [Chain.ringBonds, bonds, mem_filter, mem_univ, true_and, mem_range,
      mem_insert, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
    omega
  have hn : (x,0) ∉ bonds L (range L) 0 L := by simp [bonds]
  rw [← ring_read c a U μ, ham, hs, hb, hamiltonian, hamiltonian, sum_insert hn,
    show seam (read c a) = -bond (read c a) x 0 from rfl]
  abel

end Hubbard.RingSeries
