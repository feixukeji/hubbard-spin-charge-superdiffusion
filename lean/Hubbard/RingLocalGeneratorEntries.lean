module

public import Hubbard.RingDrift
public import Hubbard.RingSpinMean
public import Hubbard.RingObservation
public import Hubbard.RingOrigin

/-!
# Physical tile entries of the local auxiliary generator

Expand each of the three allowed contributions on one trace in the
Cartesian auxiliary basis. The same calculation works with and without
a total current on the left. No physical factors are interchanged.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingLocalGenerator
open Fock AuxRebuild RingMarked Finset
open AuxSplit (Mat aux twiceAux dot scalar)
open RingTripleLimit (S index)
open Insertion (axes e sum_axes)

variable (p : Model) (n : ℕ) [NeZero n]

/-- The tile at origin `r`, of width `w` and degree `d`. -/
def V (r w d : ℕ) : AuxSplit.Mat (Chain.Space (2*n)) :=
  RingSeries.tile annihilator p.U (r : Fin (2*n)) 0 w d

theorem V_linear (r : ℕ) :
    V p n r 1 1 = aux (AuxPhysical.S annihilator (r : Fin (2*n))) := by
  have h := W'_single_one (RingSeries.read annihilator (r : Fin (2*n))) p.U
    (range (2*n)) 0
  have he : AuxPhysical.S (RingSeries.read annihilator (r : Fin (2*n))) 0 =
      AuxPhysical.S annihilator (r : Fin (2*n)) := by
    simp only [AuxPhysical.S, AuxPhysical.bilinear, Yangian.E, RingSeries.read, zero_add]
  rw [he] at h
  exact h

private theorem read_zero :
    RingSeries.read annihilator (0 : Fin (2*n)) = annihilator := by
  funext i
  simp [RingSeries.read]

theorem V_site : V p n 0 1 2 =
    (-1/8 : ℂ) • scalar (∑ a ∈ axes, S a (0 : Fin (2*n)) * S a 0) := by
  have h := W'_single_two (annihilator (L := 2*n)) p.U (range (2*n)) 0
  rw [V, RingSeries.tile, Nat.cast_zero, read_zero, sum_axes]
  rw [dot, Fin.sum_univ_three] at h
  exact h

theorem V_bond : V p n 0 2 2 =
    (2 * (p.U : ℂ))⁻¹ • aux (AuxPhysical.j annihilator (0 : Fin (2*n)) 1) := by
  have hn := NeZero.pos n
  let y : Fin (2*n) := ⟨1, by omega⟩
  have h := W'_bond_two p.U (range (2*n)) (car_chain (2*n))
    (x := 0) (y := y) (by simp [y])
  rw [ite_eq_left (mem_range.mpr (Fin.isLt _))] at h
  have hy : y = 1 := by
    have he := Fin.cast_val_eq_self y
    simpa only [show y.val = 1 by rfl, Nat.cast_one] using he.symm
  rw [V, RingSeries.tile, Nat.cast_zero, read_zero, ← hy]
  exact h

private theorem aux_entry {A : Type*} [Ring A] [Algebra ℂ A] (X : AuxSplit.Vec A)
    (i j : Fin 2) : aux X i j = ∑ a ∈ axes, e a i j • X (index a) := by
  fin_cases i <;> fin_cases j <;>
    simp [sum_axes, e, Insertion.basis, index, aux, twiceAux] <;> module

private theorem scalar_entry {A : Type*} [Ring A] [Algebra ℂ A] (X : A) (i j : Fin 2) :
    scalar X i j = (1 : AuxSplit.Mat ℂ) i j • X := by
  change (if i = j then X else 0) = _
  rw [Matrix.one_apply]
  split <;> simp

variable (b : Bool)

def square := ∑ a ∈ axes, S a (0 : Fin (2*n)) * S a 0

def pair (a d : Axis) : ℂ :=
  ∑ r ∈ Ico 1 n, observe p b (S a 0 * S d (r : Fin (2*n)))

def current (a : Axis) : ℂ := observe p b (RingDrift.j a (0 : Fin (2*n)))

theorem site_entry (i j : Fin 2) :
    observe p b (V p n 0 1 2 i j) =
      -(observe p b (square n) • ((1/8 : ℂ) • (1 : AuxSplit.Mat ℂ))) i j := by
  rw [V_site, Matrix.smul_apply, scalar_entry, observe_smul, observe_smul,
    Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  unfold square
  ring

theorem bond_entry (i j : Fin 2) :
    observe p b (V p n 0 2 2 i j) =
      (∑ a ∈ axes, current p n b a • RingDrift.currentMatrix p a) i j := by
  rw [V_bond, Matrix.smul_apply, aux_entry, observe_smul, observe_sum, Finset.mul_sum,
    Matrix.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [observe_smul, current, RingDrift.j, zero_add, RingDrift.currentMatrix, Matrix.smul_apply,
    Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

private theorem pair_at (r : ℕ) (i j : Fin 2) :
    (∑ u, observe p b (V p n 0 1 1 i u * V p n r 1 1 u j)) =
      ∑ a ∈ axes, ∑ d ∈ axes,
        observe p b (S a 0 * S d (r : Fin (2*n))) * (e a * e d) i j := by
  have he (u : Fin 2) :
      observe p b (V p n 0 1 1 i u * V p n r 1 1 u j) =
        ∑ a ∈ axes, ∑ d ∈ axes,
          observe p b (S a 0 * S d (r : Fin (2*n))) * (e a i u * e d u j) := by
    rw [V_linear, V_linear, Nat.cast_zero, aux_entry, aux_entry, Finset.sum_mul, observe_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, observe_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, observe_smul, observe_smul, S, S]
    ring
  rw [sum_congr rfl (fun u _ => he u), sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]

theorem pair_entry (i j : Fin 2) :
    (∑ r ∈ Ico 1 n, ∑ u, observe p b (V p n 0 1 1 i u * V p n r 1 1 u j)) =
      (∑ a ∈ axes, ∑ d ∈ axes, pair p n b a d • (e a * e d)) i j := by
  simp_rw [pair_at]
  rw [sum_comm, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, Matrix.sum_apply]
  refine sum_congr rfl fun d _ => ?_
  rw [pair, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]

/-- Finite-volume generator in the auxiliary basis. -/
def generator : AuxSplit.Mat ℂ :=
  (susceptibility p .spin)⁻¹ •
    ((∑ a ∈ axes, ∑ d ∈ axes, pair p n b a d • (e a * e d)) +
     (∑ a ∈ axes, current p n b a • RingDrift.currentMatrix p a) -
     observe p b (square n) • ((1/8 : ℂ) • (1 : AuxSplit.Mat ℂ)))

/-- Exact entry identity for the actual Hermitian tiles. -/
theorem generator_entry (i j : Fin 2) :
    (susceptibility p .spin : ℂ)⁻¹ *
      (observe p b (V p n 0 1 2 i j) + observe p b (V p n 0 2 2 i j) +
        ∑ r ∈ Ico 1 n, ∑ u, observe p b (V p n 0 1 1 i u * V p n r 1 1 u j)) =
      generator p n b i j := by
  rw [site_entry, bond_entry, pair_entry]
  conv_rhs =>
    rw [generator, ← Complex.coe_smul, Complex.ofReal_inv, Matrix.smul_apply,
      smul_eq_mul, Matrix.sub_apply, Matrix.add_apply]
  congr 1
  abel

theorem generator_marked : generator p n true = RingDrift.drift p n := rfl

end Hubbard.Line.RingLocalGenerator
