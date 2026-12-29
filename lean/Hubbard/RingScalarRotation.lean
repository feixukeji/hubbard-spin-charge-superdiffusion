module

public import Hubbard.RingCyclic

/-!
# Total spin rotations of the interval coefficients

The generator always uses the full set of sites, including when it acts
on a proper interval. With the factor `i` in the physical derivation, a
rotation of the vector components is a cross product with a coordinate
unit vector.
-/

@[expose] public section
noncomputable section

namespace Hubbard.RingScalar
open AuxSplit AuxPhysical AuxEnds
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℂ A] {P X Y₁ : Vec A}

def axis (a : Fin 3) : Vec A := fun b => if b = a then 1 else 0

theorem rotated_deriv (h : Rotates P X) (a b : Fin 3) :
    AuxEnds.deriv (P a) (X b) =
      if b = nextAxis a then -X (prevAxis a)
      else if b = prevAxis a then X (nextAxis a) else 0 := by
  change Complex.I • AuxSplit.comm (P a) (X b) = _
  rw [h a b,smul_smul,Complex.I_mul_I,neg_one_smul]
  split_ifs <;> simp

theorem rotated_dv (h : Rotates P X) (a : Fin 3) :
    dv (P a) X = cross (axis a) X := by
  funext b
  rw [dv,rotated_deriv h]
  fin_cases a <;> fin_cases b <;> simp [cross,axis,nextAxis,prevAxis]

theorem dot_fixed (h : Rotates P X) (a : Fin 3) :
    AuxEnds.deriv (P a) (dot X X) = 0 := by
  fin_cases a <;>
    simp [dot,Fin.sum_univ_three,AuxEnds.deriv_mul,rotated_deriv h,nextAxis,prevAxis]

/-- The contracted outside components cancel in pairs, while the middle
component is differentiated in its original position. -/
private theorem sandwich_deriv (h : Rotates P X) (a : Fin 3) (y : A) :
    AuxEnds.deriv (P a) (∑ b, X b * y * X b) =
      ∑ b, X b * AuxEnds.deriv (P a) y * X b := by
  fin_cases a <;>
    simp [Fin.sum_univ_three,AuxEnds.deriv_mul,rotated_deriv h,nextAxis,prevAxis,add_mul] <;>
    abel

private theorem V_eq (X : Vec A) (b : Fin 3) :
    V X b = (1/3 : ℂ) •
      (X b * dot X X + (∑ i, X i * X b * X i) + dot X X * X b) := by
  simp only [V,dot,Finset.mul_sum,Finset.sum_mul,mul_assoc,Finset.sum_add_distrib,
    Finset.smul_sum,smul_add]

theorem V_dv (h : Rotates P X) (a : Fin 3) :
    dv (P a) (V X) = cross (axis a) (V X) := by
  funext b
  rw [dv,V_eq,map_smul,map_add,map_add,sandwich_deriv h,AuxEnds.deriv_mul,
    AuxEnds.deriv_mul,dot_fixed h,rotated_deriv h]
  fin_cases a <;> fin_cases b <;>
    simp [axis,cross,nextAxis,prevAxis,V_eq,Finset.sum_neg_distrib] <;> abel

private theorem rotation_lie (h : Rotates P X) (a b : Fin 3) :
    ⁅P a,X b⁆ = Complex.I • (if b = nextAxis a then X (prevAxis a)
      else if b = prevAxis a then -X (nextAxis a) else 0) := h a b

private theorem rot_add (h : Rotates P X) (g : Rotates P Y₁) : Rotates P (X + Y₁) := by
  intro a b
  change ⁅P a,(X + Y₁) b⁆ = _
  simp only [Pi.add_apply,lie_add,rotation_lie h,rotation_lie g]
  split_ifs <;> module

private theorem rot_smul (z : ℂ) (h : Rotates P X) : Rotates P (z • X) := by
  intro a b
  change ⁅P a,(z • X) b⁆ = _
  simp only [Pi.smul_apply,lie_smul,rotation_lie h]
  split_ifs <;> module

private theorem rot_zero (P : Vec A) : Rotates P 0 := by
  intro a b
  simp [AuxSplit.comm]

private theorem rot_sum {ι : Type*} {s : Finset ι} {F : ι → Vec A}
    (h : ∀ i ∈ s, Rotates P (F i)) : Rotates P (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact rot_zero _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact rot_add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem rot_Z (h : Rotates P X) : Rotates P (Z X) :=
  rot_smul Complex.I⁻¹ (rotates_cross h h)

variable {L : ℕ} [StarRing A] {c : Fin L → Spin → A}

theorem rot_M (hc : CAR c) (I : Finset (Fin L)) :
    Rotates (M c Finset.univ) (M c I) :=
  rot_sum fun i _ => M_rotates_bilinear hc (Finset.mem_univ i) (Finset.mem_univ i)

theorem rot_Y (hc : CAR c) (U : ℝ) (I : Finset (Fin L)) (B : Finset (Fin L × Fin L)) :
    Rotates (M c Finset.univ) (Y c U I B) := by
  have hs (i : Fin L) : Rotates (M c Finset.univ) (S c i) :=
    M_rotates_bilinear hc (Finset.mem_univ i) (Finset.mem_univ i)
  unfold Y
  refine rot_add (rot_sum fun i _ => rot_sum fun j _ => ?_) (rot_sum fun e _ => ?_)
  · split
    · exact rotates_cross (hs i) (hs j)
    · exact rot_zero _
  · exact rot_smul _ (M_rotates_j hc (Finset.mem_univ e.1) (Finset.mem_univ e.2))

end Hubbard.RingScalar
