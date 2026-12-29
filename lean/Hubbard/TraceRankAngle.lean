module

public import Hubbard.TraceRank

/-! # The two leading projections and the derivative of the trace -/

@[expose] public section
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
namespace Hubbard.TraceRank
open Sphere Real

variable {g h : Mat}

theorem proj_norm {n v : Direction} (hn : unit n) (hv : unit v) :
    proj n v ^ 2 = 1-gap n v := Real.sq_sqrt (sub_nonneg.mpr (gap_range hn hv).2)

theorem proj_le_one {n v : Direction} (hn : unit n) (hv : unit v) : proj n v ≤ 1 :=
  Real.sqrt_le_one.mpr (sub_le_self _ (gap_range hn hv).1)

def angle (g h : Mat) := bloch (output g h)

theorem lead_norm (hg : g.det = 1) (hh : h.det = 1) :
    ‖lead (factor g) (output g h)‖ = magnitude g h * proj (angle g h) (axis g) := by
  have h₁ := output_ne hg hh
  have he := bloch_overlap h₁ (testRow_ne (factor g))
  have hu : output g h 0 * star (testRow (factor g) 0) +
      output g h 1 * star (testRow (factor g) 1) = lead (factor g) (output g h) := by
    simp [lead,testRow,mul_comm]
  rw [hu] at he
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (magnitude_pos hg hh).le (sqrt_nonneg _))).mp ?_
  rw [he,mul_pow,magnitude_sq,angle,Real.sq_sqrt
    (sub_nonneg.mpr (gap_range (unit_bloch h₁) (axis_unit g)).2)]
  unfold gap inner3 axis
  ring

theorem col_lead_norm (hg : g.det = 1) (hh : h.det = 1) :
    √(‖(g*h) 0 0‖^2 + ‖factor g * (g*h) 0 0‖^2) = magnitude g h * proj (angle g h) pole := by
  have h₁ := output_ne hg hh
  have he := bloch_overlap h₁ e₀_ne
  have hu (u : Row) : u 0 * star (e₀ 0) + u 1 * star (e₀ 1) = u 0 := by simp [e₀]
  rw [hu,sqLen_e₀,mul_one] at he
  refine (sq_eq_sq₀ (sqrt_nonneg _) (mul_nonneg (magnitude_pos hg hh).le (sqrt_nonneg _))).mp ?_
  rw [Real.sq_sqrt (by positivity),norm_mul,mul_pow,mul_pow (magnitude g h),magnitude_sq,
    testRow_sqLen,angle,Real.sq_sqrt (sub_nonneg.mpr (gap_range (unit_bloch h₁) pole_unit).2),
    ← output_apply,he]
  unfold gap inner3 pole
  ring

theorem turn_norm (g h : Mat) : ‖turn (factor g) (output g h)‖ ≤ magnitude g h := by
  rw [turn]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
  have hm : 0 ≤ magnitude g h := sqrt_nonneg _
  apply (sq_le_sq₀ (by positivity) hm).mp
  rw [magnitude_sq,testRow_sqLen,sqLen]
  nlinarith [sq_nonneg (‖output g h 0‖ - ‖factor g‖ * ‖output g h 1‖),
    sq_nonneg (‖factor g‖*‖output g h 0‖),sq_nonneg (‖factor g‖*‖output g h 1‖)]

private theorem product_re (c : ℂ) (u : Row) :
    (star (lead c u) * turn c u).re =
      -(inner3 (blochNum u) (transverse (blochNum (testRow c)))) / 4 := by
  simp [lead,turn,Complex.mul_re,Complex.mul_im,inner3,transverse,blochNum,testRow,
    Fin.sum_univ_three,div_eq_mul_inv]
  ring

theorem lead_rotation (hg : g.det = 1) (hh : h.det = 1)
    (hp : 0 < proj (angle g h) (axis g)) :
    (turn (factor g) (output g h) / lead (factor g) (output g h)).re =
      -(inner3 (angle g h) (transverse (axis g)) / (1-gap (angle g h) (axis g))) / 4 := by
  have h₁ := output_ne hg hh
  have h₂ := testRow_ne (factor g)
  have he (v : Direction) (c : ℝ) : transverse (c • v) = c • transverse v := by
    funext j; fin_cases j <;> simp [transverse]
  have hm := (magnitude_pos hg hh).ne'
  have hr := proj_norm (unit_bloch h₁) (axis_unit g)
  change proj (angle g h) (axis g) ^ 2 = 1-gap (angle g h) (axis g) at hr
  have ht (a b : ℂ) : (a/b).re = (star b * a).re / ‖b‖^2 := by
    rw [Complex.div_re,Complex.normSq_eq_norm_sq]
    simp [Complex.mul_re]
    ring
  rw [ht,product_re,num_smul h₁,num_smul h₂,he,inner3_smul_left,inner3_smul_right,
    lead_norm hg hh,mul_pow,← hr]
  change -(sqLen (output g h) * (sqLen (testRow (factor g)) *
    inner3 (angle g h) (transverse (axis g))))/4 / _ = _
  rw [← mul_assoc (sqLen _),← magnitude_sq]
  field_simp

end Hubbard.TraceRank
