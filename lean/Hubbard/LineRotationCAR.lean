module

public import Hubbard.YangianReflection

/-!
# Spin rotations of a Hubbard CAR family

Every two by two unitary acting on the spin index preserves the canonical
anticommutation relations. Both the kinetic term and the centred on-site
interaction are invariant, so the entire zero-field Hamiltonian is invariant.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Rotation
open Spin
attribute [local instance 100] LieRing.ofAssociativeRing

abbrev Group := unitary (Matrix Spin Spin ℂ)

theorem spin_sum {B : Type*} [AddCommMonoid B] (f : Spin → B) :
    ∑ s, f s = f up + f down := by
  change ∑ s ∈ ({up, down} : Finset Spin), f s = _
  rw [Finset.sum_pair (by decide : up ≠ down)]

variable (U : Group)

theorem rows (s t : Spin) :
    ∑ r, U.val s r * star (U.val t r) = if s = t then 1 else 0 := by
  have h := congrArg (fun A : Matrix Spin Spin ℂ => A s t) (Unitary.coe_mul_star_self U)
  simpa only [Matrix.mul_apply, Unitary.coe_star, Matrix.star_apply, Matrix.one_apply] using h

theorem cols (s t : Spin) :
    ∑ r, star (U.val r s) * U.val r t = if s = t then 1 else 0 := by
  have h := congrArg (fun A : Matrix Spin Spin ℂ => A s t) (Unitary.coe_star_mul_self U)
  simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using h

variable {ι A : Type*} [Ring A] [Algebra ℂ A] (c : ι → Spin → A)

def rotate (x : ι) (s : Spin) : A := ∑ r, U.val s r • c x r

theorem reverse (x : ι) (s : Spin) :
    rotate (star U) (rotate U c) x s = c x s := by
  simp only [rotate, Finset.smul_sum, smul_smul, Unitary.coe_star, Matrix.star_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, cols]
  simp

private theorem anti_rotate (u v : Spin → ℂ) (f g : Spin → A) :
    anti (∑ i, u i • f i) (∑ i, v i • g i) =
      ∑ i, ∑ j, (u i * v j) • anti (f i) (g j) := by
  unfold anti
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    smul_smul, smul_smul, smul_add]

variable [StarRing A] [StarModule ℂ A] {c}

private theorem anti_same (hc : CAR c) (x : ι) (s t : Spin) :
    anti (rotate U c x s) (star (rotate U c x t)) =
      if s = t then 1 else 0 := by
  have h (i j : Spin) : anti (c x i) (star (c x j)) = if i = j then 1 else 0 := by
    by_cases h : i = j
    · subst j
      simp [hc.diag]
    · rw [hc.off x i x j (.inr h), ite_eq_right h]
  simp only [rotate, star_sum, star_smul, anti_rotate, h]
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_smul, rows, ite_smul, one_smul, zero_smul]

theorem car (hc : CAR c) : CAR (rotate U c) where
  aa x s y t := by simp [rotate, anti_rotate, hc.aa]
  diag x s := by simp [anti_same U hc]
  off x s y t h := by
    by_cases h' : x = y
    · subst y
      rw [anti_same U hc, ite_eq_right (h.resolve_left (not_not.mpr rfl))]
    · simp only [rotate, star_sum, star_smul, anti_rotate,
        fun i j => hc.off x i y j (.inl h'), smul_zero, Finset.sum_const_zero]

variable (c)
omit [StarModule ℂ A] in
private theorem square (hc : CAR c) (x : ι) (s : Spin) :
    num c x s * num c x s = num c x s := by
  have h0 : c x s * c x s = 0 := by
    have he := congrArg (fun a => (1/2 : ℂ) • a) (hc.aa x s x s)
    simpa only [anti, ← two_smul ℂ, smul_smul, show (1/2:ℂ)*2 = 1 by norm_num,
      one_smul, smul_zero] using he
  rw [num, hop, mul_assoc, ← mul_assoc (c x s), eq_sub_of_add_eq (hc.diag x s),
    sub_mul, one_mul, mul_assoc (star _), h0, mul_zero, sub_zero]

omit [StarModule ℂ A] in
theorem onsite (hc : CAR c) (x : ι) :
    interaction c x = (1/2 : ℂ) • ((num c x up + num c x down - 1) *
      (num c x up + num c x down - 1)) - (1/4 : ℂ) • (1:A) := by
  classical
  have comm : num c x down * num c x up = num c x up * num c x down := by
    have h := hc.num_hop x down x x up
    rw [Ring.lie_def, sub_self] at h
    exact sub_eq_zero.mp h
  simp only [interaction, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, square c hc, comm]
  module

theorem hop_sum (x y : ι) :
    hop (rotate U c) x y up + hop (rotate U c) x y down =
      hop c x y up + hop c x y down := by
  rw [← spin_sum (hop (rotate U c) x y), ← spin_sum (hop c x y)]
  simp only [hop, rotate, star_sum, star_smul, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc]
  simp only [mul_smul_comm, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, cols]
  simp

theorem invariant (hc : CAR c) (sites : Finset ι) (bonds : Finset (ι × ι)) (u μ : ℝ) :
    hamiltonian (rotate U c) sites bonds u μ 0 = hamiltonian c sites bonds u μ 0 := by
  simp only [hamiltonian, bond, charge, onsite _ (car U hc), onsite _ hc,
    num, hop_sum, Complex.ofReal_zero, mul_zero, zero_smul]

end Hubbard.Line.Rotation
