module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi

/-!
# Tensor products on a finite list of matrix slots

The row and column indices are functions on the slots. The empty family
therefore acts on a one-dimensional space. For the Hilbert space operator
norm, each single-slot insertion is a star algebra homomorphism, so the
product estimate follows from contractivity and submultiplicativity.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceTensor
open Finset

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multiple Kronecker product, in the original slot coordinates. -/
def tensor {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Fin k → Matrix ι ι ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  Matrix.of fun i j => ∏ t, A t (i t) (j t)

@[simp] theorem tensor_apply (A : Fin k → Matrix ι ι ℂ) (i j : Fin k → ι) :
    tensor A i j = ∏ t, A t (i t) (j t) := rfl

@[simp] theorem tensor_one :
    tensor (fun _ : Fin k => (1 : Matrix ι ι ℂ)) = 1 := by
  apply Matrix.ext
  intro i j
  rw [tensor_apply,Matrix.one_apply]
  by_cases he : i = j
  · subst j
    simp
  · rw [ite_eq_right he]
    obtain ⟨t,ht⟩ : ∃ t, i t ≠ j t := not_forall.mp (fun h => he (funext h))
    exact prod_eq_zero (mem_univ t) (by rw [Matrix.one_apply,ite_eq_right ht])

theorem tensor_mul (A B : Fin k → Matrix ι ι ℂ) :
    tensor (fun t => A t * B t) = tensor A * tensor B := by
  apply Matrix.ext
  intro i j
  simp only [tensor_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (fun t x => A t (i t) x * B t x (j t))]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

theorem tensor_star (A : Fin k → Matrix ι ι ℂ) :
    tensor (fun t => star (A t)) = star (tensor A) := by
  apply Matrix.ext
  intro i j
  simp only [tensor_apply,Matrix.star_apply,star_prod]

/-- The same ordered list of factors is multiplied in every slot. -/
theorem tensor_list_prod (l : List (Fin k → Matrix ι ι ℂ)) :
    tensor (fun t => (l.map (fun A => A t)).prod) = (l.map tensor).prod := by
  induction l with
  | nil => simp
  | cons A l ih => simp only [List.map_cons,List.prod_cons,tensor_mul,ih]

theorem tensor_list_prod_map {α : Type*} (l : List α) (F : α → Fin k → Matrix ι ι ℂ) :
    tensor (fun t => (l.map fun a => F a t).prod) = (l.map fun a => tensor (F a)).prod := by
  simpa only [List.map_map,Function.comp_def] using tensor_list_prod (l.map F)

theorem trace_tensor (A : Fin k → Matrix ι ι ℂ) :
    Matrix.trace (tensor A) = ∏ t, Matrix.trace (A t) := by
  simp only [Matrix.trace,Matrix.diag_apply,tensor_apply]
  exact (Fintype.prod_sum (fun t i => A t i i)).symm

/-- Insert `A` in position `i`, and identities elsewhere. -/
def single (i : Fin k) (A : Matrix ι ι ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  tensor fun t => if t = i then A else 1

theorem single_apply (i : Fin k) (A : Matrix ι ι ℂ) (x y : Fin k → ι) :
    single i A x y = A (x i) (y i) *
      ∏ t ∈ univ.erase i, (1 : Matrix ι ι ℂ) (x t) (y t) := by
  rw [single,tensor_apply,← mul_prod_erase _ _ (mem_univ i),ite_eq_left rfl]
  refine congrArg (_ * ·) (prod_congr rfl fun t ht => ?_)
  rw [ite_eq_right (mem_erase.mp ht).1]

@[simp] theorem single_one (i : Fin k) : single i (1 : Matrix ι ι ℂ) = 1 := by
  simp [single]

theorem single_mul (i : Fin k) (A B : Matrix ι ι ℂ) :
    single i (A * B) = single i A * single i B := by
  rw [single,single,single,← tensor_mul]
  apply congrArg tensor
  funext t
  by_cases h : t = i <;> simp [h]

theorem single_star (i : Fin k) (A : Matrix ι ι ℂ) :
    single i (star A) = star (single i A) := by
  rw [single,single,← tensor_star]
  apply congrArg tensor
  funext t
  by_cases h : t = i <;> simp [h]

theorem single_smul (i : Fin k) (z : ℂ) (A : Matrix ι ι ℂ) :
    single i (z • A) = z • single i A := by
  apply Matrix.ext
  intro x y
  rw [single_apply,Matrix.smul_apply,Matrix.smul_apply,single_apply,smul_mul_assoc]

def singleHom (i : Fin k) : Matrix ι ι ℂ →⋆ₐ[ℂ] Matrix (Fin k → ι) (Fin k → ι) ℂ where
  toFun := single i
  map_one' := single_one _
  map_mul' := single_mul _
  map_zero' := by
    apply Matrix.ext
    intro x y
    simp only [single_apply,Matrix.zero_apply,zero_mul]
  map_add' A B := by
    apply Matrix.ext
    intro x y
    simp only [single_apply,Matrix.add_apply,add_mul]
  commutes' z := by
    simp only [Algebra.algebraMap_eq_smul_one,single_smul,single_one]
  map_star' := single_star _

theorem norm_single_le (i : Fin k) (A : Matrix ι ι ℂ) : ‖single i A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (singleHom i) A

/-- Product of two single-slot insertions. For distinct slots this is
the tensor with precisely these two specified factors. -/
def pair (i j : Fin k) (A B : Matrix ι ι ℂ) := single i A * single j B

theorem pair_eq_tensor {i j : Fin k} (hij : i ≠ j) (A B : Matrix ι ι ℂ) :
    pair i j A B = tensor (fun t => if t = i then A else if t = j then B else 1) := by
  rw [pair,single,single,← tensor_mul]
  apply congrArg tensor
  funext t
  by_cases h : t = i
  · subst t
    simp [hij]
  · simp [h]

theorem single_commute {i j : Fin k} (hij : i ≠ j) (A B : Matrix ι ι ℂ) :
    Commute (single i A) (single j B) := by
  change pair i j A B = pair j i B A
  rw [pair_eq_tensor hij,pair_eq_tensor hij.symm]
  apply congrArg tensor
  funext t
  by_cases h : t = i
  · subst t
    simp [hij]
  · simp [h]

theorem norm_pair_le (i j : Fin k) (A B : Matrix ι ι ℂ) :
    ‖pair i j A B‖ ≤ ‖A‖ * ‖B‖ :=
  norm_mul_le_of_le (norm_single_le i A) (norm_single_le j B)

theorem norm_tensor_le (A : Fin k → Matrix ι ι ℂ) : ‖tensor A‖ ≤ ∏ t, ‖A t‖ := by
  have h (s : Finset (Fin k)) :
      ‖tensor (fun t => if t ∈ s then A t else 1)‖ ≤ ∏ t ∈ s, ‖A t‖ := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [notMem_empty,ite_false,tensor_one,prod_empty]
      cases isEmpty_or_nonempty (Fin k → ι) with
      | inl h => rw [Subsingleton.elim (1 : Matrix (Fin k → ι) (Fin k → ι) ℂ) 0,norm_zero]; exact zero_le_one
      | inr h => exact norm_one.le
    | @insert i s hi ih =>
      have he : tensor (fun t => if t ∈ insert i s then A t else 1) =
          single i (A i) * tensor (fun t => if t ∈ s then A t else 1) := by
        rw [single,← tensor_mul]
        apply congrArg tensor
        funext t
        by_cases ht : t = i
        · subst t
          simp [hi]
        · simp [ht]
      rw [he,prod_insert hi]
      exact norm_mul_le_of_le (norm_single_le i (A i)) ih
  simpa only [mem_univ,ite_true] using h univ

theorem norm_entry_le (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using (PiLp.norm_apply_le _ i).trans h

end Hubbard.TraceTensor
