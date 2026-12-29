module

public import Hubbard.TraceRankAngle

/-! # Errors of the logarithmic projection formulas -/

@[expose] public section
noncomputable section
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.TraceRank
open Sphere Real

theorem log_power_four {d : ℝ} (hd : 0 ≤ d) :
    (2 * log (1+d))^4 ≤ 768 * d := by
  have hl := log_nonneg (show (1:ℝ) ≤ 1+d by linarith)
  have hu : log (1+d) ≤ d := by linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+d)]
  rw [mul_pow]
  rcases le_total d 1 with h|h
  · have hh := pow_le_of_le_one hl (hu.trans h) (by decide : 4 ≠ 0)
    linarith
  · have he := Real.pow_div_factorial_le_exp _ hl 4
    rw [Real.exp_log (by positivity)] at he
    norm_num [Nat.factorial] at he
    linarith

theorem log_rank_estimate {x R p δ : ℝ} (hx : 0 ≤ x) (hr : 0 < R)
    (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 ≤ δ) (hδ : 1 ≤ R*δ) (he : |x-R*p| ≤ δ) :
    |log (1+x^2)/2 - (log R + log p)| ≤ 2 * (δ * p⁻¹) ∧
    (log (1+x^2)/2 - (log R + log p))^4 ≤ 768 * (δ * p⁻¹) := by
  let y := √(1+x^2)
  let d := δ * p⁻¹
  have hy : 1 ≤ y := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  have hy' := zero_lt_one.trans_le hy
  have hxy : x ≤ y := Real.le_sqrt_of_sq_le (by linarith)
  have hyx : y ≤ 1+x := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have hd' : δ ≤ d := le_mul_of_one_le_right hd (one_le_inv₀ hp |>.mpr hp')
  have h0 := hd.trans hd'
  have ha : 1 ≤ R*p*d := by unfold d; field_simp; exact hδ
  have hy₁ : y ≤ R*p*(1+d)^2 := by
    have hh := mul_le_mul_of_nonneg_right ha h0
    nlinarith [(abs_le.mp he).2]
  have hy₂ : R*p ≤ y*(1+d) := by
    nlinarith [(abs_le.mp he).1,mul_le_mul_of_nonneg_right hy h0]
  have hb : |log y - (log R + log p)| ≤ 2 * log (1+d) := by
    have h₁ := log_le_log hy' hy₁
    have h₂ := log_le_log (by positivity) hy₂
    rw [log_mul (by positivity) (by positivity),log_pow,log_mul hr.ne' hp.ne'] at h₁
    rw [log_mul hr.ne' hp.ne',log_mul hy'.ne' (by positivity)] at h₂
    push_cast at h₁
    exact abs_le.mpr ⟨by linarith [log_nonneg (by linarith : 1 ≤ 1+d)], by linarith⟩
  rw [← Real.log_sqrt (show 0 ≤ 1+x^2 by positivity)]
  refine ⟨hb.trans (by have := log_le_sub_one_of_pos (by positivity : 0 < 1+d)
                       change _ ≤ 2*d; linarith),?_⟩
  rw [← Even.pow_abs (by decide : Even 4)]
  exact (pow_le_pow_left₀ (abs_nonneg _) hb 4).trans (log_power_four h0)

def logLead (g h : Mat) (v : Direction) := log (magnitude g h) + log (proj (angle g h) v)
def traceErr (g h : Mat) := traceLog (g*h) - logLead g h (axis g)
def colErr (g h : Mat) := colLog (g*h) - logLead g h pole
def diff (g : Mat) := traceLog g - colLog g

theorem diff_eq (g h : Mat) :
    diff (g*h) = traceErr g h - colErr g h +
      (log (proj (angle g h) (axis g)) - log (proj (angle g h) pole)) := by
  unfold diff traceErr colErr logLead
  ring

variable {g h : Mat}

theorem traceErr_bound (hg : g.det = 1) (hh : h.det = 1)
    (hp : 0 < proj (angle g h) (axis g)) :
    |traceErr g h| ≤ 2 * (defect g h * (proj (angle g h) (axis g))⁻¹) ∧
    traceErr g h ^ 4 ≤ 768 * (defect g h * (proj (angle g h) (axis g))⁻¹) := by
  have he := (abs_norm_sub_norm_le _ _).trans (trace_le hg h)
  rw [lead_norm hg hh] at he
  exact log_rank_estimate (norm_nonneg _) (magnitude_pos hg hh) hp
    (proj_le_one (unit_bloch (output_ne hg hh)) (axis_unit _))
    (defect_nonneg _ _) (magnitude_defect hg hh) he

theorem colErr_bound (hg : g.det = 1) (hh : h.det = 1)
    (hp : 0 < proj (angle g h) pole) :
    |colErr g h| ≤ 2 * (defect g h * (proj (angle g h) pole)⁻¹) ∧
    colErr g h ^ 4 ≤ 768 * (defect g h * (proj (angle g h) pole)⁻¹) := by
  have he := colLen_le hg h
  rw [col_lead_norm hg hh] at he
  exact log_rank_estimate (x := colLen (g*h)) (sqrt_nonneg _) (magnitude_pos hg hh) hp
    (proj_le_one (unit_bloch (output_ne hg hh)) pole_unit)
    (defect_nonneg _ _) (magnitude_defect hg hh) he

theorem angle_log_eq (hg : g.det = 1) (hh : h.det = 1) {v : Direction} (hv : unit v) :
    log (proj (angle g h) v) = log (1-gap (angle g h) v)/2 :=
  Real.log_sqrt (sub_nonneg.mpr (gap_range (unit_bloch (output_ne hg hh)) hv).2)

theorem rotation_transpose (g : Mat) : rotation gᵀ = rotation g := by
  simp [rotation,tangent_eq]

theorem colLog_transpose (g : Mat) : colLog gᵀ = log (1+sizeSq g)/2 := by
  rw [colLog,colLen,Real.sq_sqrt (by positivity),sizeSq_eq,Matrix.transpose_apply,
    Matrix.transpose_apply]

end Hubbard.TraceRank
