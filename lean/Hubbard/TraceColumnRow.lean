module

public import Hubbard.TraceRankIntegral
public import Hubbard.TraceTranspose
public import Hubbard.SphereMixed

/-!
# Regularizing the first row and retaining the Hermite mark

The difference between the regularized row logarithm and the stretch
has a fourth moment bounded by three times the mean inverse squared row
length. Transpose symmetry exchanges the regularized row and column
logarithms while retaining the longitudinal endpoint.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Topology
open scoped Matrix Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceRank
open Sphere TraceBrownian TraceSystem

namespace Column

def rowLog (g : Mat) := Real.log (1 + sizeSq g) / 2

def regularization (g : Mat) := rowLog g - stretch g

@[fun_prop] theorem measurable_rowLog : Measurable rowLog := by
  unfold rowLog
  fun_prop

@[fun_prop] theorem measurable_regularization : Measurable regularization :=
  measurable_rowLog.sub (measurable_logLen.comp measurable_first)

theorem regularization_four {g : Mat} (hg : g.det = 1) :
    ‖regularization g‖ ^ 4 ≤ 3 * (sizeSq g)⁻¹ := by
  have hs := sizeSq_pos hg
  have he : regularization g = Real.log (1 + (sizeSq g)⁻¹) / 2 := by
    change Real.log (1 + sizeSq g) / 2 - Real.log (sizeSq g) / 2 = _
    rw [← sub_div, ← Real.log_div (by positivity) hs.ne', add_div, div_self hs.ne',
      one_div, add_comm]
  rw [he, Real.norm_eq_abs, Even.pow_abs (by decide : Even 4)]
  linarith only [log_power_four (inv_pos.mpr hs).le]

/-- Uniform in the scale and the nonnegative time, with decay as the
product of squared scale and time grows. -/
theorem regularization_lp (r : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ω => regularization (flow r t ω)) 4 prob ∧
    lpNorm (fun ω => regularization (flow r t ω)) 4 prob ≤
      (3 * Real.exp (-(r^2/2)*t))^((4 : ℝ)⁻¹) := by
  have hm : AEStronglyMeasurable (fun ω => regularization (flow r t ω)) prob :=
    (measurable_regularization.comp
      (show Measurable (flow r t) from TraceReplica.measurable_atTime ..)).aestronglyMeasurable
  have hi : Integrable (fun ω => (sizeSq (flow r t ω))⁻¹) prob :=
    (evolves_invLen (fun _ : Unit => r) () e₀_ne).integrable ht
  have hb : ∀ᵐ ω ∂prob, ‖regularization (flow r t ω)‖ ^ (4 : ℝ≥0∞).toReal ≤
      3 * (sizeSq (flow r t ω))⁻¹ := by
    filter_upwards [ae_det_flow r ht] with ω hω
    rw [ENNReal.toReal_ofNat, Real.rpow_ofNat]
    exact regularization_four hω
  have h₄ : Integrable (fun ω => ‖regularization (flow r t ω)‖ ^ (4 : ℝ≥0∞).toReal) prob := by
    refine (hi.const_mul 3).mono' (hm.norm.aemeasurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hb] with ω hω
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine ⟨(integrable_norm_rpow_iff hm (by norm_num) (by finiteness)).mp h₄, ?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by finiteness) hm]
  have he := integral_mono_ae h₄ (hi.const_mul 3) hb
  rw [integral_const_mul, sizeSq_inverse r ht] at he
  simpa only [ENNReal.toReal_ofNat] using
    Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) he (by positivity : 0 ≤ (4 : ℝ)⁻¹)

theorem marked_transpose (r : ℝ) :
    (∫ ω, hermite ω * colLog (flow r 1 ω) ∂prob) =
      ∫ ω, hermite ω * rowLog (flow r 1 ω) ∂prob := by
  have hm : Measurable (fun p : Mat × ℝ => (p.2^2 - 1) * colLog p.1) := by fun_prop
  have he := ((transpose_flow r 1 zero_le_one).comp hm).integral_eq
  simpa only [Function.comp_def, TraceReplica.markTime, Real.sqrt_one, one_mul,
    colLog_transpose, rowLog, hermite] using he

theorem marked_error (r : ℝ) :
    |(∫ ω, hermite ω * colLog (flow r 1 ω) ∂prob) - markedStretch r| ≤
      lpNorm hermite 2 prob * (3 * Real.exp (-(r^2/2)))^((4 : ℝ)⁻¹) := by
  obtain ⟨hm, hn⟩ := regularization_lp r zero_le_one
  have h₂ := hm.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
  have hs : Integrable (fun ω => hermite ω * stretch (flow r 1 ω)) prob :=
    memLp_hermite.integrable_mul (memLp_stretch r)
  have hi : Integrable (fun ω => hermite ω * regularization (flow r 1 ω)) prob :=
    memLp_hermite.integrable_mul h₂
  have he (ω : Ω) : hermite ω * rowLog (flow r 1 ω) =
      hermite ω * stretch (flow r 1 ω) + hermite ω * regularization (flow r 1 ω) := by
    rw [regularization, mul_sub, add_sub_cancel]
  rw [marked_transpose, markedStretch]
  simp_rw [he]
  rw [integral_add hs hi, add_sub_cancel_left]
  rw [mul_one] at hn
  exact (TraceLp.cauchy memLp_hermite h₂).trans (mul_le_mul_of_nonneg_left
    ((TraceLp.lower hm (by norm_num)).trans hn) lpNorm_nonneg)

end Column

theorem marked_column_limit :
    Tendsto (fun r : ℝ => ∫ ω, Sphere.hermite ω * colLog (TraceSystem.flow r 1 ω) ∂prob)
      atTop (𝓝 (1/3)) := by
  have ht : Tendsto (fun r : ℝ => r^2/2) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
  have he : Tendsto (fun r : ℝ => 3 * Real.exp (-(r^2/2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)).const_mul 3
  have hb : Tendsto (fun r : ℝ =>
      lpNorm hermite 2 prob * (3 * Real.exp (-(r^2/2)))^((4 : ℝ)⁻¹)) atTop (𝓝 0) := by
    have hc := Real.continuous_rpow_const (by norm_num : 0 ≤ (4 : ℝ)⁻¹)
    simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (4 : ℝ)⁻¹ ≠ 0), mul_zero]
      using ((hc.tendsto 0).comp he).const_mul (lpNorm hermite 2 prob)
  have hd : Tendsto (fun r : ℝ =>
      (∫ ω, hermite ω * colLog (flow r 1 ω) ∂prob) - markedStretch r) atTop (𝓝 0) :=
    squeeze_zero_norm (fun r => Column.marked_error r) hb
  simpa only [sub_add_cancel, zero_add] using hd.add markedStretch_limit

end Hubbard.TraceRank
