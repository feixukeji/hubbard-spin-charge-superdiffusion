module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

/-!
# Spin identities for the auxiliary interval matrix

Use cyclic coordinates on `Fin 3`, in the order x, y, z. Products in the
physical algebra always retain their indicated order. In particular the
rotation law is imposed on `(P,P)` and `(P,Yp)`, never on `(Yp,Yp)`.
-/

@[expose] public section
noncomputable section

namespace Hubbard.AuxSplit
open Complex

abbrev Vec (A : Type*) := Fin 3 → A

def nextAxis (a : Fin 3) : Fin 3 := a + 1
def prevAxis (a : Fin 3) : Fin 3 := a + 2

@[local simp] private lemma nn (a : Fin 3) : nextAxis (nextAxis a) = prevAxis a := by
  fin_cases a <;> rfl
@[local simp] private lemma np (a : Fin 3) : nextAxis (prevAxis a) = a := by
  fin_cases a <;> rfl
@[local simp] private lemma pn (a : Fin 3) : prevAxis (nextAxis a) = a := by
  fin_cases a <;> rfl
@[local simp] private lemma pp (a : Fin 3) : prevAxis (prevAxis a) = nextAxis a := by
  fin_cases a <;> rfl
@[local simp] private lemma ne_n (a : Fin 3) : a ≠ nextAxis a := by fin_cases a <;> decide
@[local simp] private lemma ne_p (a : Fin 3) : a ≠ prevAxis a := by fin_cases a <;> decide
@[local simp] private lemma n_ne (a : Fin 3) : nextAxis a ≠ a := (ne_n a).symm
@[local simp] private lemma p_ne (a : Fin 3) : prevAxis a ≠ a := (ne_p a).symm
@[local simp] private lemma n_ne_p (a : Fin 3) : nextAxis a ≠ prevAxis a := by
  fin_cases a <;> decide
@[local simp] private lemma p_ne_n (a : Fin 3) : prevAxis a ≠ nextAxis a := (n_ne_p a).symm

variable {A : Type*} [Ring A]

private lemma sum_cyclic (a : Fin 3) (f : Vec A) :
    ∑ b, f b = f a + f (nextAxis a) + f (prevAxis a) := by
  rw [Fin.sum_univ_three]
  fin_cases a
  · rfl
  · change _ = f 1 + f 2 + f 0
    abel
  · change _ = f 2 + f 0 + f 1
    abel

def comm (x y : A) := x * y - y * x
def dot (P Q : Vec A) := ∑ a, P a * Q a
def cross (P Q : Vec A) : Vec A := fun a =>
  P (nextAxis a) * Q (prevAxis a) - P (prevAxis a) * Q (nextAxis a)

/-- Distinct sides of the cut commute componentwise. -/
def Separated (P Q : Vec A) : Prop := ∀ a b, Commute (P a) (Q b)

variable {P Q Yp Yq : Vec A}

theorem Separated.symm (h : Separated P Q) : Separated Q P := fun a b => (h b a).symm

private lemma Separated.swap (h : Separated P Q) (a b : Fin 3) :
    Q b * P a = P a * Q b := (h a b).symm.eq

private lemma Separated.swap_mul (h : Separated P Q) (a b : Fin 3) (x : A) :
    Q b * (P a * x) = P a * (Q b * x) := by rw [← mul_assoc, h.swap, mul_assoc]

private lemma Separated.comm_zero (h : Separated P Q) (a b : Fin 3) :
    comm (P a) (Q b) = 0 := sub_eq_zero.mpr (h a b).eq

theorem Separated.cross_flip (h : Separated P Q) : cross Q P = -cross P Q := by
  funext a
  simp only [cross, h.swap, Pi.neg_apply, neg_sub]

theorem Separated.dot_flip (h : Separated P Q) : dot Q P = dot P Q := by
  simp only [dot, h.swap]

private lemma comm_sub (x y z : A) : comm x (y - z) = comm x y - comm x z := by
  unfold comm
  noncomm_ring

private lemma sub_comm (x y z : A) : comm (x - y) z = comm x z - comm y z := by
  unfold comm
  noncomm_ring

private lemma comm_mul (x y z : A) : comm x (y * z) = comm x y * z + y * comm x z := by
  unfold comm
  noncomm_ring

private lemma comm_flip (x y : A) : comm x y = -comm y x := (neg_sub _ _).symm

variable [Algebra ℂ A]

/-- `[Pᵃ,Xᵇ] = i ε_{abc} Xᶜ`, with the sum over `c` evaluated. -/
def Rotates (P X : Vec A) : Prop := ∀ a b, comm (P a) (X b) =
  I • (if b = nextAxis a then X (prevAxis a) else if b = prevAxis a then -X (nextAxis a) else 0)

/-- The two nonzero terms of `ε_{abc}[Yᵇ,Yᶜ] / (2i)` agree. -/
def Z (Y : Vec A) : Vec A := fun a => I⁻¹ • comm (Y (nextAxis a)) (Y (prevAxis a))

/-- Full symmetrization of `Mᵃ Mᵇ Mᵇ` has three distinct orderings with equal weight. -/
def V (M : Vec A) : Vec A := fun a => ∑ b,
  (1/3 : ℂ) • (M a * M b * M b + M b * M a * M b + M b * M b * M a)

def jordan (x y : A) := (1/2 : ℂ) • (x * y + y * x)

/-- The fully symmetrized `(P · Q) P` when the two sides commute. -/
def mixed (P Q : Vec A) : Vec A := fun a => ∑ b, jordan (P a) (P b) * Q b

def squareTimes (P Q : Vec A) : Vec A := fun a => dot P P * Q a

private lemma jordan_self (x : A) : jordan x x = x * x := by unfold jordan; module
private lemma jordan_flip (x y : A) : jordan x y = jordan y x := by
  unfold jordan
  rw [add_comm]

theorem dot_add_self (h : Separated P Q) :
    dot (P + Q) (P + Q) = dot P P + dot Q Q + (2 : ℂ) • dot P Q := by
  simp only [dot, Pi.add_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [mul_add, add_mul, h.swap]
  module

set_option maxHeartbeats 1000000 in
theorem V_add (h : Separated P Q) :
    V (P + Q) = V P + V Q + (2 : ℂ) • (mixed P Q + mixed Q P) +
      (squareTimes P Q + squareTimes Q P) := by
  funext a
  simp only [V, mixed, squareTimes, dot, Pi.add_apply, Pi.smul_apply, Finset.sum_mul,
    Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [jordan, mul_add, add_mul, smul_mul_assoc, mul_assoc, h.swap, h.swap_mul]
  module

/-! ## The three mixed commutators in `Z` -/

private lemma product_comm (h : Separated P Q) (a b c d : Fin 3) :
    comm (P a * Q b) (P c * Q d) =
      jordan (Q b) (Q d) * comm (P a) (P c) + jordan (P a) (P c) * comm (Q b) (Q d) := by
  simp only [comm, jordan, mul_sub, add_mul, smul_mul_assoc, mul_assoc, h.swap, h.swap_mul]
  module

private lemma cross_comm (h : Separated P Q) (hp : Rotates P P) (hq : Rotates Q Q)
    (a : Fin 3) :
    comm (cross P Q (nextAxis a)) (cross P Q (prevAxis a)) =
      I • (mixed P Q a + mixed Q P a) := by
  unfold Rotates at hp hq
  simp only [cross, nn, np, pn, pp, sub_comm, comm_sub, product_comm h, mixed, sum_cyclic a]
  simp [hp, hq, jordan_self, jordan_flip (P (prevAxis a)) (P a),
    jordan_flip (Q (prevAxis a)) (Q a)]
  module

private lemma internal_left (hp : Rotates P Yp) (h : Separated Yp Q) (a : Fin 3) :
    comm (Yp (nextAxis a)) (cross P Q (prevAxis a)) -
      comm (Yp (prevAxis a)) (cross P Q (nextAxis a)) = I • cross Yp Q a := by
  unfold Rotates at hp
  simp [cross, comm_sub, comm_mul, h.comm_zero, comm_flip (Yp _) (P _), hp]
  module

private lemma internal_right (hq : Rotates Q Yq) (h : Separated P Yq) (a : Fin 3) :
    comm (Yq (nextAxis a)) (cross P Q (prevAxis a)) -
      comm (Yq (prevAxis a)) (cross P Q (nextAxis a)) = I • cross P Yq a := by
  unfold Rotates at hq
  simp [cross, comm_sub, comm_mul, h.symm.comm_zero, comm_flip (Yq _) (Q _), hq]
  module

omit [Algebra ℂ A] in
private lemma comm_expand (x y u x' y' v : A) :
    comm (x + y + u) (x' + y' + v) =
      comm x x' + comm y y' + (comm x y' - comm x' y) +
      (comm x v - comm x' u) + (comm y v - comm y' u) + comm u v := by
  unfold comm
  noncomm_ring

theorem Z_add (h : Separated P Q) (hl : Separated Yp Q) (hr : Separated P Yq)
    (hy : Separated Yp Yq) (hp : Rotates P P) (hq : Rotates Q Q)
    (hpy : Rotates P Yp) (hqy : Rotates Q Yq) :
    Z (Yp + Yq + cross P Q) = Z Yp + Z Yq + (cross Yp Q + cross P Yq) +
      (mixed P Q + mixed Q P) := by
  funext a
  simp only [Z, Pi.add_apply, comm_expand, hy.comm_zero, sub_self, add_zero,
    internal_left hpy hl, internal_right hqy hr, cross_comm h hp hq, smul_add,
    inv_smul_smul₀ I_ne_zero]
  abel

/-! ## Scalar and vector parts of the nested auxiliary commutator -/

theorem dot_cross_sub (h : Separated P Q) (hp : Rotates P P) :
    dot P (cross P Q) - dot (cross P Q) P = (2 * I) • dot P Q := by
  unfold Rotates at hp
  have term (a : Fin 3) :
      comm (P a) (cross P Q a) =
        I • (P (nextAxis a) * Q (nextAxis a) + P (prevAxis a) * Q (prevAxis a)) := by
    simp [cross, comm_sub, comm_mul, h.comm_zero, hp]
    module
  unfold dot
  rw [← Finset.sum_sub_distrib]
  change (∑ a, comm (P a) (cross P Q a)) = _
  simp only [term, sum_cyclic 0, nn, np, pn, pp]
  module

theorem cross_cross_sub (h : Separated P Q) :
    cross P (cross P Q) - cross (cross P Q) P =
      (2 : ℂ) • (mixed P Q - squareTimes P Q) := by
  funext a
  simp only [Pi.sub_apply, Pi.smul_apply, cross, mixed, squareTimes, dot, sum_cyclic a,
    nn, np, pn, pp, jordan, smul_mul_assoc, mul_sub, sub_mul, add_mul, mul_assoc,
    h.swap]
  module

end Hubbard.AuxSplit
