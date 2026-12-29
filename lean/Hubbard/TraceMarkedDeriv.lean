module

public import Hubbard.TraceMarkedDerivBound
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Drift derivative of the marked logarithmic trace

Differentiate the common series version under the integral, using an
integrable local Lipschitz bound. At each fixed drift near zero the
integral agrees with the one defined by the direct spectral solution.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica TraceNodes TraceLog

theorem measurable_marked_series (z : ℂ) (ξ : ℝ) :
    Measurable (fun ω => m ω * H (series z ξ ω)) := by
  have hs : Measurable (series z ξ) := by
    unfold series
    refine Measurable.tsum fun q => measurable_const.fun_mul ?_
    unfold X coeff
    exact Finset.measurable_fun_sum _ fun _ _ => measurable_solution_entry _ _ _ _
  exact (measurable_W 2 1).fun_mul (continuous_H.measurable.comp hs)

theorem integrable_marked_series_zero (z : ℂ) :
    Integrable (fun ω => m ω * H (series z 0 ω)) prob := by
  have hs : MemLp (series z 0) 2 prob := memLp_value2 false z
  have hH : MemLp (fun ω => H (series z 0 ω)) 2 prob := by
    refine hs.norm.mono' (continuous_H.comp_aestronglyMeasurable hs.aestronglyMeasurable)
      (ae_of_all _ fun ω => ?_)
    simpa only [Real.norm_eq_abs, show H 0 = 0 by simp [H, argument], sub_zero] using
      abs_H_sub_le (series z 0 ω) 0
  let _ := TraceLp.two
  exact ((memLp_m (p := 2) (by finiteness)).mul hH (r := 1)).integrable le_rfl

theorem ae_marked_series_deriv (r : ℝ) (hr : 0 < r) :
    ∀ᵐ ω ∂prob, HasDerivAt (fun ξ : ℝ => m ω * H (series (target r) ξ ω))
      (r * (m ω * f' r ω)) 0 := by
  filter_upwards [ae_series_deriv (target r), ae_f'_eq r] with ω hs hf
  refine ((hasDerivAt_H hs).const_mul (m ω)).congr_deriv ?_
  rw [hf]
  change m ω * vel (series (target r) 0 ω) (seriesDerivative (target r) ω) =
    r * (m ω * (vel (series (target r) 0 ω) (seriesDerivative (target r) ω) / r))
  field_simp

theorem marked_series_deriv (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun ξ : ℝ => ∫ ω, m ω * H (series (target r) ξ ω) ∂prob)
      (r * ∫ ω, m ω * f' r ω ∂prob) 0 := by
  have h := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := fun ξ ω => m ω * H (series (target r) ξ ω))
    (F' := fun ω => r * (m ω * f' r ω))
    (bound := fun ω => ‖m ω‖ * (2 * driftMajorant (target r) ω))
    (Ioo_mem_nhds (by norm_num : -(1/2:ℝ) < 0) (by norm_num : (0:ℝ) < 1/2))
    (Eventually.of_forall fun ξ => (measurable_marked_series _ ξ).aestronglyMeasurable)
    (integrable_marked_series_zero (target r))
    ((integrable_m_f' r).const_mul r).aestronglyMeasurable
    (ae_marked_lipschitz (target r)) (integrable_marked_majorant (target r))
    (ae_marked_series_deriv r hr)
  rw [← integral_const_mul]
  exact h.2

/-- The drift derivative on the direct spectral side of the marked identity. -/
theorem marked_deriv (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun ξ : ℝ => ∫ ω, m ω * TraceLog.H (tr (TraceNodes.target r) ξ ω) ∂prob)
      (r * ∫ ω, m ω * f' r ω ∂prob) 0 := by
  refine (marked_series_deriv r hr).congr_of_eventuallyEq ?_
  filter_upwards with ξ
  refine integral_congr_ae ?_
  filter_upwards [series_eq (target r) ξ] with ω hω
  rw [hω]

end Hubbard.TraceSystem
