module

public import Hubbard.TraceSolution
public import Hubbard.TraceSystem
public import Hubbard.TraceSplitLawLimit
public import Mathlib.Data.Matrix.Composition

/-!
# Lifted systems for the second and third small-time remainders

The first coordinates record the Taylor coefficients. The last coordinate
keeps the remaining powers of the real parameter, without division by
that parameter. Blocks are indexed by the level first.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceReplica
open TraceBrownian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Expansion

def pack (n : ℕ) :
    Matrix (Fin n) (Fin n) (Matrix ι ι ℂ) ≃ₐ[ℝ] Matrix (Fin n × ι) (Fin n × ι) ℂ :=
  Matrix.compAlgEquiv (Fin n) ι ℂ ℝ

end Expansion

open Expansion
variable (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)

def remD (a : ℝ) : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ :=
  pack 3 !![0, 0, D; 0, 0, a • D; 0, 0, a^2 • D]

def remV (a : ℝ) (i : Fin 3) : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ :=
  pack 3 !![0, V i, 0; 0, 0, V i; 0, 0, a • V i]

def remainder (a : ℝ) (ω : Ω) : Matrix ι ι ℂ :=
  Matrix.of fun i j => solution (remD D a) (remV V a) ω (0,i) (2,j)

def rem3D (a : ℝ) : Matrix (Fin 4 × ι) (Fin 4 × ι) ℂ :=
  pack 4 !![0, 0, D, 0; 0, 0, 0, D; 0, 0, 0, a • D; 0, 0, 0, a^2 • D]

def rem3V (a : ℝ) (i : Fin 3) : Matrix (Fin 4 × ι) (Fin 4 × ι) ℂ :=
  pack 4 !![0, V i, 0, 0; 0, 0, V i, 0; 0, 0, 0, V i; 0, 0, 0, a • V i]

def remainder3 (a : ℝ) (ω : Ω) : Matrix ι ι ℂ :=
  Matrix.of fun i j => solution (rem3D D a) (rem3V V a) ω (0,i) (3,j)

@[fun_prop] theorem continuous_remD : Continuous (remD D) := by
  apply continuous_matrix
  rintro ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases j <;> simp [remD,pack] <;> fun_prop

@[fun_prop] theorem continuous_remV : Continuous (remV V) := by
  refine continuous_pi fun l => continuous_matrix ?_
  rintro ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases j <;> simp [remV,pack] <;> fun_prop

@[fun_prop] theorem continuous_rem3D : Continuous (rem3D D) := by
  apply continuous_matrix
  rintro ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases j <;> simp [rem3D,pack] <;> fun_prop

@[fun_prop] theorem continuous_rem3V : Continuous (rem3V V) := by
  refine continuous_pi fun l => continuous_matrix ?_
  rintro ⟨i,x⟩ ⟨j,y⟩
  fin_cases i <;> fin_cases j <;> simp [rem3V,pack] <;> fun_prop

namespace Expansion

omit [Fintype ι] [DecidableEq ι] in
def linear (x : Fin 3 → ℝ) : Matrix ι ι ℂ := ∑ i, x i • V i

omit [Fintype ι] in
theorem step_eq (N : ℕ) (x : Fin 3 → ℝ) :
    step D V N x = 1 + (N:ℝ)⁻¹ • D + ∑ i, x i • V i := by
  apply Matrix.ext
  intro i j
  simp only [step,Matrix.of_apply,affine,Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]

def base (a : ℝ) (H J : Matrix ι ι ℂ) := 1 + a • H + a^2 • J

def lift2 (a : ℝ) (H J : Matrix ι ι ℂ) : Matrix (Fin 3) (Fin 3) (Matrix ι ι ℂ) :=
  !![1, H, J; 0, 1, H + a • J; 0, 0, base a H J]

def lift3 (a : ℝ) (H J : Matrix ι ι ℂ) : Matrix (Fin 4) (Fin 4) (Matrix ι ι ℂ) :=
  !![1, H, J, 0; 0, 1, H, J; 0, 0, 1, H + a • J; 0, 0, 0, base a H J]

omit [Fintype ι] in
theorem scaled_step (a : ℝ) (N : ℕ) (x : Fin 3 → ℝ) :
    step (a^2 • D) (fun i => a • V i) N x = base a (linear V x) ((N:ℝ)⁻¹ • D) := by
  rw [step_eq,base,linear,Finset.smul_sum]
  simp only [Fin.sum_univ_three]
  module

theorem step2 (a : ℝ) (N : ℕ) (x : Fin 3 → ℝ) :
    (pack 3).symm (step (remD D a) (remV V a) N x) =
      lift2 a (linear V x) ((N:ℝ)⁻¹ • D) := by
  rw [step_eq]
  simp only [remD,remV,map_add,map_one,map_sum,map_smul,AlgEquiv.symm_apply_apply]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [lift2,base,linear,Fin.sum_univ_three] <;> module

theorem step3 (a : ℝ) (N : ℕ) (x : Fin 3 → ℝ) :
    (pack 4).symm (step (rem3D D a) (rem3V V a) N x) =
      lift3 a (linear V x) ((N:ℝ)⁻¹ • D) := by
  rw [step_eq]
  simp only [rem3D,rem3V,map_add,map_one,map_sum,map_smul,AlgEquiv.symm_apply_apply]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [lift3,base,linear,Fin.sum_univ_three] <;> module

end Expansion
end Hubbard.TraceReplica
