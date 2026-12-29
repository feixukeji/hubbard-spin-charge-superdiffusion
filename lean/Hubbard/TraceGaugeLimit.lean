module

public import Hubbard.TraceGaugeLimitLaw
public import Hubbard.TraceCurve
public import Hubbard.TraceLpCurve
public import Hubbard.TraceRank

/-!
# Drift correction for the marked logarithmic trace

Apply the joint gauge law to the product of the endpoint and an
observable of the solution. The shifted mark times the Gaussian density
is square-integrable, as is the logarithmic trace on either side.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica TraceNodes

namespace Gauge

theorem continuous_traceLog : Continuous TraceRank.traceLog :=
  continuous_H.comp (continuous_id.matrix_trace (n := Fin 2) (R := ℂ))

theorem memLp_traceLog {X : Ω → TraceRank.Mat} (hX : MemLp X 2 prob) :
    MemLp (fun ω => TraceRank.traceLog (X ω)) 2 prob := by
  refine (hX.norm.add hX.norm).mono'
    (continuous_traceLog.comp_aestronglyMeasurable hX.aestronglyMeasurable)
    (ae_of_all _ fun ω => ?_)
  have hh := TraceLog.abs_H_sub_le (X ω).trace 0
  rw [show TraceLog.H 0 = 0 by simp [TraceLog.H,TraceLog.argument],sub_zero,sub_zero] at hh
  rw [Real.norm_eq_abs,TraceRank.traceLog]
  refine hh.trans ?_
  rw [Matrix.trace,Fin.sum_univ_two]
  exact (norm_add_le ..).trans (add_le_add (TraceTensor.norm_entry_le _ 0 0)
    (TraceTensor.norm_entry_le _ 1 1))

/-- The shifted endpoint with the likelihood ratio included is in L²
for every translation, without a smallness assumption. -/
theorem memLp_shifted_mark (d : ℝ) :
    MemLp (fun ω => (m ω - d) * Real.exp (d*m ω - d^2/2)) 2 prob := by
  have hl : HasLaw m (gaussianReal 0 1) prob :=
    (isBrownianReal_W 2).toIsPreBrownianReal.hasLaw_eval 1
  have he : MemLp (fun ω => Real.exp (d*m ω)) 4 prob := by
    have hm : Measurable (fun ω => Real.exp (d*m ω)) :=
      (measurable_const.mul (measurable_W 2 1)).exp
    rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable (by norm_num) (by finiteness)]
    have hi := hl.integrable_comp
      (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (4*d))
    simpa only [Function.comp_def,ENNReal.toReal_ofNat,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Real.rpow_ofNat,← Real.exp_nat_mul,Nat.cast_ofNat,mul_assoc] using hi
  let _ := TraceLp.four
  simp only [Real.exp_sub,div_eq_mul_inv]
  exact ((memLp_m (p := 4) (by finiteness)).sub (memLp_const d)).fun_mul
    (he.mul_const (Real.exp (d^2 * (2:ℝ)⁻¹))⁻¹)

theorem integrable_marked (z : ℂ) (ξ : ℝ) :
    Integrable (fun ω => m ω * TraceRank.traceLog (G z ξ ω)) prob := by
  let _ := TraceLp.two
  exact (memLp_m (p := 2) (by finiteness)).integrable_mul
    (memLp_traceLog (memLp_solution_matrix_two (spectralD z ξ) (spectralV z)))

theorem integrable_shifted (z : ℂ) (d θ : ℝ) :
    Integrable (fun ω => (m ω - d) * Real.exp (d*m ω - d^2/2) *
      TraceRank.traceLog (G z 0 ω * rot θ)) prob := by
  let _ := TraceLp.two
  exact (memLp_shifted_mark d).integrable_mul
    (memLp_traceLog ((memLp_solution_matrix_two (spectralD z 0) (spectralV z)).mul_const (rot θ)))

end Gauge

/-- Change of measure for a marked observable of the matrix solution. -/
theorem gauge_integral_observable (r ξ : ℝ) (f : TraceRank.Mat → ℝ) (hf : Measurable f) :
    (∫ ω, m ω * f (G (target r) ξ ω) ∂prob) =
      ∫ ω, (m ω - 2*r*ξ) * Real.exp ((2*r*ξ)*m ω - (2*r*ξ)^2/2) *
        f (G (target r) 0 ω * rot (-2*r^2*ξ)) ∂prob := by
  have h := (gauge_limit_law r ξ).comp
    (show Measurable (fun x : TraceRank.Mat × ℝ => x.2 * f x.1) from
      measurable_snd.mul (hf.comp measurable_fst))
  refine h.integral_eq.trans ?_
  have hm : Measurable m := measurable_W 2 1
  rw [Gauge.tilt,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [Function.comp_apply,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
  exact integral_congr_ae (ae_of_all _ fun _ => by ring)

theorem gauge_integral (r ξ : ℝ) :
    (∫ ω, m ω * TraceRank.traceLog (G (TraceNodes.target r) ξ ω) ∂prob) =
      ∫ ω, (m ω - 2*r*ξ) * Real.exp ((2*r*ξ)*m ω - (2*r*ξ)^2/2) *
        TraceRank.traceLog (G (TraceNodes.target r) 0 ω * rot (-2*r^2*ξ)) ∂prob :=
  gauge_integral_observable r ξ _ Gauge.continuous_traceLog.measurable

end Hubbard.TraceSystem
