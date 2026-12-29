module

public import Hubbard.TraceLp

/-! # Integrability of the spectral observable and its drift response -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceNodes TraceLog

theorem memLp_m {p : ℝ≥0∞} (hp : p ≠ ∞) : MemLp m p prob :=
  ((isBrownianReal_W 2).toIsPreBrownianReal.hasLaw_eval 1).memLp (memLp_id_gaussianReal' p hp)

theorem memLp_value4 (b : Bool) (z : ℂ) : MemLp (valueAt b z) 4 prob := by
  simpa using memLp_valueAt b z 2 (by decide)

theorem memLp_value2 (b : Bool) (z : ℂ) : MemLp (valueAt b z) 2 prob :=
  (memLp_value4 b z).mono_exponent (by norm_num)

theorem continuous_argument : Continuous argument := by unfold argument; fun_prop

theorem continuous_H : Continuous H := by
  exact (continuous_argument.log (fun z => (argument_pos z).ne')).div_const _

theorem measurable_vel : Measurable (fun p : ℂ × ℂ => vel p.1 p.2) := by
  unfold vel argument
  fun_prop

theorem memLp_f (r : ℝ) : MemLp (f r 0) 4 prob := by
  have h := memLp_value4 false (target r)
  have hm := continuous_H.comp_aestronglyMeasurable h.aestronglyMeasurable
  have hi : MemLp (fun ω => H (valueAt false (target r) ω)) 4 prob := by
    refine h.norm.mono' hm (Eventually.of_forall fun ω => ?_)
    have hh := abs_H_sub_le (valueAt false (target r) ω) 0
    rw [show H 0 = 0 by simp [H,argument],sub_zero,sub_zero] at hh
    exact hh
  change MemLp (fun ω => (H (valueAt false (target r) ω) - r^2/2) / r) 4 prob
  simp only [div_eq_mul_inv]
  exact (hi.sub (memLp_const (r^2 * (2:ℝ)⁻¹))).mul_const r⁻¹

theorem ae_f'_eq (r : ℝ) :
    f' r =ᵐ[prob] (fun ω => vel (valueAt false (target r) ω) (valueAt true (target r) ω) / r) :=
  (ae_f_deriv r).mono fun _ h => h.deriv

theorem memLp_f' (r : ℝ) : MemLp (f' r) 2 prob := by
  have h := memLp_value2 false (target r)
  have k := memLp_value2 true (target r)
  rw [memLp_congr_ae (ae_f'_eq r)]
  simp_rw [div_eq_mul_inv]
  refine MemLp.mul_const ?_ _
  exact k.norm.mono' (measurable_vel.comp_aemeasurable
    (h.aemeasurable.prodMk k.aemeasurable)).aestronglyMeasurable
      (Eventually.of_forall fun _ => abs_vel_le ..)

theorem integrable_m_f' (r : ℝ) : Integrable (fun ω => m ω * f' r ω) prob := by
  let _ := TraceLp.two
  exact ((memLp_m (p := 2) (by finiteness)).mul (memLp_f' r) (r := 1)).integrable le_rfl

theorem measurable_logPoly (r : ℝ) (N : ℕ)
    (h : AEMeasurable (approxZ r N (taylorDegree N) false) prob) :
    AEStronglyMeasurable (logPoly r N 0) prob := by
  let F := fun z : ℂ => ((approx (cap N) (logDegree N)).eval (argument z) - r^2/2) / r
  have hc : Continuous F :=
    (((approx _ _).continuous.comp continuous_argument).sub continuous_const).div_const _
  exact (hc.measurable.comp_aemeasurable h).aestronglyMeasurable

theorem measurable_logPoly' (r : ℝ) (N : ℕ)
    (h : ∀ b, AEMeasurable (approxZ r N (taylorDegree N) b) prob) :
    AEStronglyMeasurable (logPoly' r N) prob := by
  have hv := measurable_vel.comp_aemeasurable ((h false).prodMk (h true))
  have ha := continuous_argument.measurable.comp_aemeasurable (h false)
  have h1 : AEMeasurable (fun _ : Ω => (1:ℝ)) prob := aemeasurable_const
  exact (((h1.sub ((h1.sub
    (ha.div_const (cap N))).pow_const (logDegree N))).mul hv).div_const r).aestronglyMeasurable.congr
      ((ae_logPoly_deriv r N).mono fun _ he => he.symm)

end Hubbard.TraceSystem
