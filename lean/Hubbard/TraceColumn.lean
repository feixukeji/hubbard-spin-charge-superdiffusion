module

public import Hubbard.TraceColumnRow

/-!
# Comparing column logarithms and row stretches

The upper left entry is invariant under transpose. Comparing the two
regularized logarithms to this common entry reduces the fourth moment
to an angular logarithm and the error of regularizing the row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceRank
open Sphere TraceBrownian TraceSystem

namespace Column

def corner (g : Mat) := TraceLog.H (g 0 0)

@[fun_prop] theorem measurable_corner : Measurable corner := by
  unfold corner TraceLog.H TraceLog.argument
  fun_prop

theorem corner_sq {g : Mat} (hg : g.det = 1) :
    ‖g 0 0‖^2 = sizeSq g * (1 - gap (bloch (first g)) pole) := by
  have h := bloch_overlap (first_ne hg) e₀_ne
  have he (u : Row) : u 0 * star (e₀ 0) + u 1 * star (e₀ 1) = u 0 := by simp [e₀]
  rw [he, first_apply, sqLen_e₀, mul_one] at h
  rw [h]
  change sqLen (first g) * _ = sqLen (first g) * _
  unfold gap pole inner3
  ring

private theorem log_gap {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) (hy' : y ≤ 1) :
    |Real.log (1+s)/2 - Real.log (1+s*y)/2| ≤ |Real.log y|/2 := by
  have h₁ := Real.log_le_log (by positivity : 0 < 1+s*y)
    (add_le_add le_rfl (mul_le_of_le_one_right hs hy'))
  have h₂ := Real.log_le_log (by positivity : 0 < (1+s)*y)
    (by linarith : (1+s)*y ≤ 1+s*y)
  rw [Real.log_mul (by positivity) hy.ne'] at h₂
  rw [abs_of_nonneg (by linarith : 0 ≤ Real.log (1+s)/2 - Real.log (1+s*y)/2),
    abs_of_nonpos (Real.log_nonpos hy.le hy')]
  linarith

theorem row_corner_bound {t : ℝ} (ht : 1 ≤ t) :
    ∀ᵐ ω ∂prob, ‖rowLog (tail t ω) - corner (tail t ω)‖ ≤ ‖angleLog e₀ pole t ω‖ := by
  have hu := (ae_unit_direction e₀_ne (zero_le_one.trans ht)).mono
    fun _ hn => gap_range hn pole_unit
  have hlt := (angle_power_bound ht (measurable_U e₀ pole t) hu
    (sphere_moments e₀_ne pole_unit ht).1).1
  filter_upwards [ae_tail_det ht, hu, hlt] with ω hg hω hω'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, rowLog, corner, TraceLog.H, TraceLog.argument,
    corner_sq hg]
  exact (log_gap (sizeSq_pos hg).le (sub_pos.mpr hω') (sub_le_self 1 hω.1)).trans
    (div_le_self (abs_nonneg _) (by norm_num))

theorem row_corner_lp {t : ℝ} (ht : 1 ≤ t) :
    MemLp (fun ω => rowLog (tail t ω) - corner (tail t ω)) 4 prob ∧
    lpNorm (fun ω => rowLog (tail t ω) - corner (tail t ω)) 4 prob ≤ angleLogCost := by
  have hu := (ae_unit_direction e₀_ne (zero_le_one.trans ht)).mono
    fun _ hn => gap_range hn pole_unit
  obtain ⟨ha, he⟩ := angle_log_lp ht (measurable_U e₀ pole t) hu
    (sphere_moments e₀_ne pole_unit ht).1
  have hm : AEStronglyMeasurable (fun ω => rowLog (tail t ω) - corner (tail t ω)) prob :=
    (show Measurable (fun ω => rowLog (tail t ω) - corner (tail t ω)) by fun_prop).aestronglyMeasurable
  have h₄ := ha.mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ 8)
  refine ⟨h₄.of_le hm (row_corner_bound ht), ?_⟩
  refine (TraceLp.mono hm h₄.norm (row_corner_bound ht)).trans ?_
  rw [lpNorm_norm ha.aestronglyMeasurable]
  exact (TraceLp.lower ha (by norm_num)).trans he

theorem col_corner_lp {t : ℝ} (ht : 1 ≤ t) :
    MemLp (fun ω => colLog (tail t ω) - corner (tail t ω)) 4 prob ∧
    lpNorm (fun ω => colLog (tail t ω) - corner (tail t ω)) 4 prob ≤ angleLogCost := by
  have hm : Measurable (fun p : Mat × ℝ => colLog p.1 - corner p.1) := by fun_prop
  have he : IdentDistrib (fun ω => colLog (tail t ω) - corner (tail t ω))
      (fun ω => rowLog (tail t ω) - corner (tail t ω)) prob prob := by
    simpa only [Function.comp_def, colLog_transpose, corner, Matrix.transpose_apply, rowLog,
      tail] using (transpose_flow 1 t (zero_le_one.trans ht)).comp hm
  obtain ⟨hi, hb⟩ := row_corner_lp ht
  exact ⟨he.symm.memLp_snd hi, (congrArg ENNReal.toReal (he.eLpNorm_eq 4)).le.trans hb⟩

end Column

open Column

/-- The difference of the column logarithm and the first row stretch
has a uniformly bounded fourth moment on intervals of length at least one. -/
theorem column_stretch :
    ∃ C > (0 : ℝ), ∀ t : ℝ, 1 ≤ t →
      MemLp (fun ω => colLog (tail t ω) - Sphere.stretch (tail t ω)) 4 prob ∧
      lpNorm (fun ω => colLog (tail t ω) - Sphere.stretch (tail t ω)) 4 prob ≤ C := by
  have ha : 0 ≤ angleLogCost := lpNorm_nonneg.trans (row_corner_lp (t := 1) le_rfl).2
  refine ⟨angleLogCost + angleLogCost + (3 : ℝ)^((4 : ℝ)⁻¹), by positivity, ?_⟩
  intro t ht
  obtain ⟨hx, h₁⟩ := col_corner_lp ht
  obtain ⟨hy, h₂⟩ := row_corner_lp ht
  obtain ⟨hz, h₃⟩ := regularization_lp 1 (zero_le_one.trans ht)
  have he : (fun ω => colLog (tail t ω) - stretch (tail t ω)) =
      (fun ω => colLog (tail t ω) - corner (tail t ω)) -
      (fun ω => rowLog (tail t ω) - corner (tail t ω)) +
      (fun ω => regularization (tail t ω)) := by
    funext ω
    simp only [Pi.add_apply, Pi.sub_apply, regularization]
    abel
  rw [he]
  refine ⟨(hx.sub hy).add hz, (lpNorm_add_le (hx.sub hy) (by norm_num)).trans
    (add_le_add ((lpNorm_sub_le hx (by norm_num)).trans (add_le_add h₁ h₂)) (h₃.trans ?_))⟩
  exact Real.rpow_le_rpow (by positivity)
    (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by linarith))) (by positivity)

end Hubbard.TraceRank
