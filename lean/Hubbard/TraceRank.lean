module

public import Hubbard.SphereAngles
public import Hubbard.SphereMixed

/-!
# A deterministic rank-one approximation for the last independent interval

We keep the first row of `g`. The determinant fixes the component of its
second row orthogonal to the first. This gives one common scale for the
trace and the first column of `g h`.
-/

@[expose] public section
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
namespace Hubbard.TraceRank
open Sphere Real
abbrev Mat := AuxSplit.Mat ℂ

def first (g : Mat) : Row := e₀ ᵥ* g
def factor (g : Mat) := (g 1 0 * conj (g 0 0) + g 1 1 * conj (g 0 1)) / (sizeSq g : ℂ)
def testRow (c : ℂ) : Row := ![1,conj c]
def axis (g : Mat) := bloch (testRow (factor g))
def pole := bloch e₀
def magnitude (g h : Mat) := √(sqLen (first g ᵥ* h) * sqLen (testRow (factor g)))
def defect (g h : Mat) := 2*‖h‖ / √(sizeSq g)
def output (g h : Mat) := first g ᵥ* h
def lead (c : ℂ) (u : Row) := u 0 + c * u 1
def turn (c : ℂ) (u : Row) := (-Complex.I/2)*u 0 + (Complex.I/2)*(c*u 1)
def proj (n v : Direction) := √(1-gap n v)
def colLen (g : Mat) := √(‖g 0 0‖^2 + ‖g 1 0‖^2)
def colLog (g : Mat) := Real.log (1+colLen g^2)/2
def traceLog (g : Mat) := TraceLog.H g.trace
def tangent (g : Mat) := Matrix.trace (g * Line.Insertion.e .z)
def rotation (g : Mat) := TraceLog.vel g.trace (tangent g)

theorem first_apply (g : Mat) (i : Fin 2) : first g i = g 0 i := by
  simp [first,e₀,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

theorem sizeSq_eq (g : Mat) : sizeSq g = ‖g 0 0‖^2 + ‖g 0 1‖^2 := by
  change sqLen (first g) = _
  simp [sqLen,first_apply]

theorem testRow_ne (c : ℂ) : testRow c ≠ 0 := fun h => by simpa [testRow] using congrFun h 0
theorem axis_unit (g : Mat) : unit (axis g) := unit_bloch (testRow_ne _)
theorem pole_unit : unit pole := unit_bloch e₀_ne

variable {g h : Mat}

theorem sizeSq_pos (hg : g.det = 1) : 0 < sizeSq g :=
  sqLen_vecMul_pos g e₀ hg e₀_ne

theorem first_ne (hg : g.det = 1) : first g ≠ 0 := by
  have hp : 0 < sqLen (first g) := sizeSq_pos hg
  exact fun he => by simp [he,sqLen] at hp

theorem output_ne (hg : g.det = 1) (hh : h.det = 1) : output g h ≠ 0 := by
  have hp := sqLen_vecMul_pos h _ hh (first_ne hg)
  exact fun he => by change first g ᵥ* h = 0 at he; simp [he,sqLen] at hp

theorem testRow_sqLen (c : ℂ) : sqLen (testRow c) = 1+‖c‖^2 := by simp [sqLen,testRow]

theorem magnitude_pos (hg : g.det = 1) (hh : h.det = 1) : 0 < magnitude g h :=
  sqrt_pos.mpr (mul_pos (sqLen_pos (output_ne hg hh)) (sqLen_pos (testRow_ne _)))

theorem magnitude_sq (g h : Mat) :
    magnitude g h ^ 2 = sqLen (output g h) * sqLen (testRow (factor g)) :=
  Real.sq_sqrt (by unfold sqLen; positivity)

theorem defect_nonneg (g h : Mat) : 0 ≤ defect g h := by unfold defect; positivity

theorem magnitude_defect (hg : g.det = 1) (hh : h.det = 1) :
    1 ≤ magnitude g h * defect g h := by
  have hx := sizeSq_pos hg
  have hy := magnitude_pos hg hh
  rw [defect,← mul_div_assoc,le_div_iff₀ (by positivity),one_mul]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,magnitude_sq,testRow_sqLen,mul_pow]
  have hb : sizeSq g ≤ 4 * sqLen (output g h) * ‖h‖^2 := sqLen_le_sqLen_vecMul h (first g) hh
  have hu := sqLen_pos (output_ne hg hh)
  linarith [mul_nonneg (mul_nonneg hu.le (sq_nonneg ‖factor g‖)) (sq_nonneg ‖h‖)]

theorem residual (hg : g.det = 1) :
    sqLen (fun j => g 1 j - factor g * g 0 j) = (sizeSq g)⁻¹ := by
  have hp := sizeSq_pos hg
  have hc : (sizeSq g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hs : (sizeSq g : ℂ) = g 0 0 * conj (g 0 0) + g 0 1 * conj (g 0 1) := by
    rw [sizeSq_eq,Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq,Complex.ofReal_add]
  have hdet := Matrix.det_fin_two g
  rw [hg] at hdet
  have h₀ : g 1 0 - factor g*g 0 0 = -conj (g 0 1) / (sizeSq g:ℂ) := by
    unfold factor
    field_simp
    rw [hs]
    linear_combination (conj (g 0 1)) * hdet
  have h₁ : g 1 1 - factor g*g 0 1 = conj (g 0 0) / (sizeSq g:ℂ) := by
    unfold factor
    field_simp
    rw [hs]
    linear_combination -(conj (g 0 0)) * hdet
  simp only [sqLen,h₀,h₁,norm_div,norm_neg,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hp,div_pow]
  rw [← add_div,add_comm,← sizeSq_eq]
  field_simp

theorem output_apply (g h : Mat) (i : Fin 2) : output g h i = (g*h) 0 i := by
  rw [output,first,Matrix.vecMul_vecMul]
  exact first_apply .. 

theorem residual_le (hg : g.det = 1) (h : Mat) (j : Fin 2) :
    ‖(g*h) 1 j - factor g * (g*h) 0 j‖ ≤ defect g h := by
  let d : Row := fun i => g 1 i - factor g * g 0 i
  have he : (g*h) 1 j - factor g * (g*h) 0 j = (d ᵥ* h) j := by
    simp [d,Matrix.vecMul,dotProduct,Matrix.mul_apply,Fin.sum_univ_two]
    ring
  rw [he]
  apply (sq_le_sq₀ (norm_nonneg _) (defect_nonneg g h)).mp
  have hu : ‖(d ᵥ* h) j‖^2 ≤ sqLen (d ᵥ* h) := by
    fin_cases j <;> simp [sqLen]
  refine hu.trans ((sqLen_vecMul_le h d).trans_eq ?_)
  rw [show sqLen d = _ from residual hg,defect,div_pow,Real.sq_sqrt (sizeSq_pos hg).le]
  ring

theorem trace_le (hg : g.det = 1) (h : Mat) :
    ‖(g*h).trace - lead (factor g) (output g h)‖ ≤ defect g h := by
  simpa [Matrix.trace,Fin.sum_univ_two,lead,output_apply] using residual_le hg h 1

theorem tangent_eq (g : Mat) : tangent g = (-Complex.I/2)*g 0 0 + (Complex.I/2)*g 1 1 := by
  simp [tangent,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,Line.Insertion.e,
    Line.Insertion.basis,AuxSplit.aux,AuxSplit.twiceAux]
  ring

theorem tangent_le (hg : g.det = 1) (h : Mat) :
    ‖tangent (g*h) - turn (factor g) (output g h)‖ ≤ defect g h := by
  rw [tangent_eq,turn,output_apply,output_apply,add_sub_add_left_eq_sub,← mul_sub,norm_mul,
    norm_div,Complex.norm_I,Complex.norm_ofNat]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (residual_le hg h 1)

private theorem length_diff (a b c : ℂ) :
    |√(‖a‖^2+‖b‖^2) - √(‖a‖^2+‖c‖^2)| ≤ ‖b-c‖ := by
  have h (x y : ℂ) : √(‖a‖^2+‖x‖^2) ≤ ‖x-y‖ + √(‖a‖^2+‖y‖^2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have hh : ‖y‖ ≤ √(‖a‖^2+‖y‖^2) :=
      Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    have he := pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_sub_add x y) 2
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ ‖a‖^2+‖y‖^2),
      mul_le_mul_of_nonneg_left hh (norm_nonneg (x-y))]
  have hh := h c b
  rw [norm_sub_rev] at hh
  exact abs_sub_le_iff.mpr ⟨by linarith [h b c],by linarith⟩

theorem colLen_le (hg : g.det = 1) (h : Mat) :
    |colLen (g*h) - √(‖(g*h) 0 0‖^2 + ‖factor g * (g*h) 0 0‖^2)| ≤ defect g h :=
  (length_diff _ _ _).trans (residual_le hg h 0)

end Hubbard.TraceRank
