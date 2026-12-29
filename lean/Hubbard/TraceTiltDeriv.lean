module

public import Hubbard.TraceTiltDerivBound
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Probability.Moments.IntegrableExpMul

/-!
# Differentiating the tilted, marked logarithmic trace

The mark is a standard normal variable. Its exponential moments control
the shifted density on a fixed interval, and the matrix solution has a
finite second moment. Hölder's inequality does not require independence
between the mark and the matrix.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica TraceRank

namespace Tilt

theorem exp_abs_memLp (c : ℝ) : MemLp (fun ω => Real.exp (c * |m ω|)) 4 prob := by
  have hm : HasLaw m (gaussianReal 0 1) prob :=
    (isBrownianReal_W 2).toIsPreBrownianReal.hasLaw_eval 1
  have hi (s : ℝ) : Integrable (fun ω => Real.exp (s * m ω)) prob :=
    hm.integrable_comp (integrable_exp_mul_gaussianReal s)
  have hmeas : Measurable (fun ω => Real.exp (c * |m ω|)) := by
    have h : Measurable m := measurable_W 2 1
    fun_prop
  refine (integrable_norm_rpow_iff hmeas.aestronglyMeasurable
    (by norm_num : (4:ℝ≥0∞) ≠ 0) (by finiteness)).mp ?_
  have h := integrable_exp_mul_abs (hi (4*c)) (hi (-(4*c)))
  simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_nat_mul, Nat.cast_ofNat, ← mul_assoc]
  exact h

theorem envelope_memLp (a : ℝ) : MemLp (fun ω => envelope a (m ω)) 2 prob := by
  let _ := TraceLp.eight
  let _ := TraceLp.four
  have h : MemLp (fun ω => |m ω| + |a|) 8 prob :=
    (memLp_m (p := 8) (by finiteness)).abs.add (memLp_const _)
  have hq : MemLp (fun ω => (|m ω| + |a|)^2 + 1) 4 prob := by
    simp only [sq]
    exact (h.fun_mul h (r := 4)).add (memLp_const _)
  exact hq.fun_mul (exp_abs_memLp |a|)

private theorem trace_measurable : Measurable (fun g : Mat => g.trace) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  fun_prop

theorem traceLog_measurable : Measurable traceLog :=
  continuous_H.measurable.comp trace_measurable

theorem rotation_measurable : Measurable rotation := by
  have ht : Measurable tangent :=
    trace_measurable.comp (measurable_id.mul_const (Line.Insertion.e .z))
  exact measurable_vel.comp (trace_measurable.prodMk ht)

variable {g : Ω → Mat}

theorem traceLog_memLp (hg : Measurable g) (hi : MemLp g 2 prob) :
    MemLp (fun ω => traceLog (g ω)) 2 prob :=
  (hi.norm.const_mul 2).mono' (traceLog_measurable.comp hg).aestronglyMeasurable
    (ae_of_all _ fun ω => traceLog_le (g ω))

theorem rotation_memLp (hg : Measurable g) (hi : MemLp g 2 prob) :
    MemLp (fun ω => rotation (g ω)) 2 prob :=
  hi.norm.mono' (rotation_measurable.comp hg).aestronglyMeasurable
    (ae_of_all _ fun ω => rotation_le (g ω))

theorem integrand_measurable (hg : Measurable g) (a b t : ℝ) :
    Measurable (fun ω => integrand a b (m ω) (g ω) t) := by
  have hm : Measurable m := measurable_W 2 1
  have hw : Measurable (fun ω => weight a (m ω) t) := by
    unfold weight density
    fun_prop
  exact hw.fun_mul (traceLog_measurable.comp (hg.mul measurable_const))

theorem integral_deriv (hg : Measurable g) (hi : MemLp g 2 prob) (a b : ℝ) :
    HasDerivAt (fun t => ∫ ω, integrand a b (m ω) (g ω) t ∂prob)
      (a * (∫ ω, (m ω ^ 2 - 1) * traceLog (g ω) ∂prob) +
       b * (∫ ω, m ω * rotation (g ω) ∂prob)) 0 := by
  let _ := TraceLp.two
  have hm : MemLp m 2 prob := memLp_m (by finiteness)
  have hl := traceLog_memLp hg hi
  have h₀ : Integrable (fun ω => integrand a b (m ω) (g ω) 0) prob := by
    simp only [integrand_zero]
    exact hm.integrable_mul hl
  have h₁ : Integrable (fun ω => (m ω ^ 2 - 1) * traceLog (g ω)) prob :=
    Sphere.memLp_hermite.integrable_mul hl
  have h₂ : Integrable (fun ω => m ω * rotation (g ω)) prob :=
    hm.integrable_mul (rotation_memLp hg hi)
  have h₃ : Integrable (fun ω => slope a b (m ω) (g ω) 0) prob := by
    simp only [slope_zero]
    exact (h₁.const_mul a).add (h₂.const_mul b)
  have hbound : Integrable (fun ω => (2*|a| + |b|) * (envelope a (m ω) * ‖g ω‖)) prob :=
    ((envelope_memLp a).integrable_mul hi.norm).const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t ω => integrand a b (m ω) (g ω) t)
    (F' := fun t ω => slope a b (m ω) (g ω) t)
    (bound := fun ω => (2*|a| + |b|) * (envelope a (m ω) * ‖g ω‖))
    (Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one)
    (Eventually.of_forall fun t => (integrand_measurable hg a b t).aestronglyMeasurable)
    h₀ h₃.aestronglyMeasurable
    (ae_of_all _ fun ω t ht => slope_le a b (m ω) (g ω) t (abs_lt.mpr ht).le)
    hbound (ae_of_all _ fun ω t _ => integrand_deriv a b (m ω) (g ω) t)
  refine h.2.congr_deriv ?_
  simp only [slope_zero]
  rw [integral_add (h₁.const_mul a) (h₂.const_mul b), integral_const_mul, integral_const_mul]

end Tilt

/-- Drift derivative on the Gaussian-tilted side of the marked identity. -/
theorem tilted_deriv (r : ℝ) :
    let g := G (TraceNodes.target r) 0
    HasDerivAt (fun ξ : ℝ => ∫ ω,
      (m ω - 2*r*ξ) * Real.exp ((2*r*ξ)*m ω - (2*r*ξ)^2/2) *
        traceLog (g ω * rot (-2*r^2*ξ)) ∂prob)
      (2*r * (∫ ω, (m ω^2-1)*traceLog (g ω) ∂prob) -
       2*r^2 * (∫ ω, m ω * rotation (g ω) ∂prob)) 0 := by
  let g := G (TraceNodes.target r) 0
  have hg : Measurable g := measurable_solution _ _
  have hi : MemLp g 2 prob := memLp_solution_matrix_two _ _
  refine (Tilt.integral_deriv hg hi (2*r) (-2*r^2)).congr_deriv ?_
  rw [neg_mul, neg_mul, ← sub_eq_add_neg]

end Hubbard.TraceSystem
