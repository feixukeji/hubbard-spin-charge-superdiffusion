module

public import Hubbard.Bilinear

/-!
# Mixed-spin CAR bilinears and the longitudinal Yangian charge

The algebraic formulas hold for arbitrary representations of the CAR.
The arguments of the cross product remain in their original order,
including when one of them touches a spin-current bond.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Yangian
open Spin
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι A : Type*} [Ring A] [StarRing A]

def opp : Spin → Spin
  | up => down
  | down => up

@[simp] lemma opp_opp (s : Spin) : opp (opp s) = s := by cases s <;> rfl
@[simp] lemma opp_ne (s : Spin) : opp s ≠ s := by cases s <;> decide
@[simp] lemma ne_opp (s : Spin) : s ≠ opp s := (opp_ne s).symm

variable (c : ι → Spin → A)

/-- Bilinear with independent spin labels on its two ends. -/
def E (x : ι) (s : Spin) (y : ι) (t : Spin) := star (c x s) * c y t

@[simp] lemma E_diag (x y : ι) (s : Spin) : E c x s y s = hop c x y s := rfl

/-- The two ladder components, indexed by the spin of the created mode. -/
def S (x : ι) (s : Spin) := E c x s x (opp s)

variable {c}

omit [StarRing A] in
theorem lie_product (B X Y : A) : ⁅B, X * Y⁆ = ⁅B,X⁆ * Y + X * ⁅B,Y⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

omit [StarRing A] in
theorem product_lie (X Y B : A) : ⁅X * Y, B⁆ = X * ⁅Y,B⁆ + ⁅X,B⁆ * Y := by
  simp only [Ring.lie_def]
  noncomm_ring

omit [StarRing A] in
private lemma comm_odd (u v w : A) : ⁅u * v, w⁆ = u * anti v w - anti w u * v := by
  simp only [Ring.lie_def, anti]
  noncomm_ring

section
variable [DecidableEq ι] (h : CAR c)
include h

lemma E_create (x : ι) (s : Spin) (y : ι) (t : Spin) (z : ι) (u : Spin) :
    ⁅E c x s y t, star (c z u)⁆ = if y = z ∧ t = u then star (c x s) else 0 := by
  rw [E, comm_odd, h.cc, zero_mul, sub_zero]
  split
  · next he => obtain ⟨rfl,rfl⟩ := he; rw [h.diag, mul_one]
  · next he => rw [h.off _ _ _ _ (not_and_or.mp he), mul_zero]

lemma E_destroy (x : ι) (s : Spin) (y : ι) (t : Spin) (z : ι) (u : Spin) :
    ⁅E c x s y t, c z u⁆ = if x = z ∧ s = u then -c y t else 0 := by
  rw [E, comm_odd, h.aa, mul_zero, zero_sub]
  split
  · next he => obtain ⟨rfl,rfl⟩ := he; rw [h.diag, one_mul]
  · next he => rw [h.off z u x s ((not_and_or.mp he).imp Ne.symm Ne.symm), zero_mul, neg_zero]

/-- The matrix-unit commutator for all spin labels. -/
theorem E_lie (x : ι) (s : Spin) (y : ι) (t : Spin)
    (z : ι) (u : Spin) (w : ι) (v : Spin) :
    ⁅E c x s y t, E c z u w v⁆ =
      (if y = z ∧ t = u then E c x s w v else 0) -
      (if x = w ∧ s = v then E c z u y t else 0) := by
  rw [show E c z u w v = star (c z u) * c w v from rfl, lie_product, E_create h, E_destroy h]
  split_ifs <;> simp [E, sub_eq_add_neg]

/-- Normal ordering the two ladder bilinears uses a single CAR contraction. -/
theorem E_product (s : Spin) (x b d y : ι) :
    E c x s b (opp s) * E c d (opp s) y s =
      ((if b = d then 1 else 0) - hop c d b (opp s)) * hop c x y s := by
  have hc : Commute (hop c d b (opp s)) (star (c x s)) := by
    rw [commute_iff_lie_eq]
    simpa using E_create h d (opp s) b (opp s) x s
  have hr : c b (opp s) * star (c d (opp s)) =
      (if b = d then 1 else 0) - hop c d b (opp s) := by
    apply eq_sub_of_add_eq
    split
    · next he => subst d; exact h.diag _ _
    · next he => exact h.off _ _ _ _ (Or.inl he)
  rw [E, E, ← mul_assoc, mul_assoc (star (c x s)), hr]
  have he : Commute ((if b = d then 1 else (0:A)) - hop c d b (opp s)) (star (c x s)) := by
    split
    · exact (Commute.one_left _).sub_left hc
    · exact (Commute.zero_left _).sub_left hc
  rw [← he.eq, mul_assoc]
  rfl

end

variable [Algebra ℂ A] (c)

/-- Transverse components of the oriented current. -/
def J (x y : ι) (s : Spin) :=
  (-Complex.I) • (E c x s y (opp s) - E c y s x (opp s))

/-- Longitudinal Pauli bilinear. -/
def T3 (x y : ι) := (1/2 : ℂ) • (hop c x y up - hop c x y down)

@[simp] theorem T3_diag (x : ι) : T3 c x x = spinZ c x := rfl

def K3 (x y z : ι) := T3 c x z + T3 c z x - (2:ℂ) • spinZ c y

omit [StarRing A] in
def cross (u v : Spin → A) := (Complex.I / 2) • (u up * v down - u down * v up)

def A3 (x y : ι) := cross (S c x) (J c x y) - cross (J c x y) (S c y)
def C3 (x y : ι) := cross (S c x) (S c y)
def JS3 (x y z : ι) := cross (J c x y) (S c z)

variable {c}

/-- The spin-resolved identity preceding equation (dy) in Section 3.1. -/
theorem normal_order (h : CAR c) (s : Spin) {x y : ι} (hxy : x ≠ y) :
    Complex.I • (S c x s * J c x y (opp s) - J c x y s * S c y (opp s)) =
      (num c y (opp s) - num c x (opp s)) * hop c x y s +
      (num c x s - num c y s) * hop c y x (opp s) := by
  classical
  have he (a b d z : ι) := E_product h s a b d z
  simp only [S, J, opp_opp, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, he,
    ite_eq_right hxy, num, smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hc (z : ι) : Commute (hop c y x (opp s)) (hop c z z s) := by
    rw [commute_iff_lie_eq, h.hop_hop]
    simp
  simp only [(hc x).eq, (hc y).eq]
  noncomm_ring

end Hubbard.Yangian
