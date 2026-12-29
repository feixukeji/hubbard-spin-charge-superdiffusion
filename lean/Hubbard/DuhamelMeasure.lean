module

public import Hubbard.DuhamelFactor
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Duhamel reweighting of a finite spectral measure

Reweighting preserves the atom at frequency zero, and the difference of
the two Green–Kubo integrals is bounded uniformly in time. No moment
condition or absolute continuity of the input measure is required.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace Hubbard

def duhamelMeasure (β : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  ν.withDensity (fun ω => ENNReal.ofReal (gBeta β ω))

theorem duhamelMeasure_le (β : ℝ) (ν : Measure ℝ) :
    duhamelMeasure β ν ≤ ν := by
  refine le_trans ?_ (withDensity_one (μ := ν)).le
  apply withDensity_mono
  exact Eventually.of_forall fun ω => by
    simpa using ENNReal.ofReal_le_ofReal (gBeta_bounds β ω).2

instance duhamelMeasure_finite (β : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsFiniteMeasure (duhamelMeasure β ν) :=
  ⟨lt_of_le_of_lt (duhamelMeasure_le β ν Set.univ) (measure_lt_top ν _)⟩

@[simp] theorem duhamelMeasure_zero (β : ℝ) (ν : Measure ℝ) :
    duhamelMeasure β ν {0} = ν {0} := by
  rw [duhamelMeasure, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
  simp

theorem integral_duhamelMeasure (β : ℝ) (ν : Measure ℝ) (f : ℝ → ℝ) :
    (∫ ω, f ω ∂duhamelMeasure β ν) = ∫ ω, gBeta β ω * f ω ∂ν := by
  rw [duhamelMeasure, integral_withDensity_eq_integral_toReal_smul
    (gBeta_continuous β).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun ω => by
    simp only [ENNReal.toReal_ofReal (gBeta_bounds β ω).1.le, smul_eq_mul])

theorem integrable_gBeta_mul {ν : Measure ℝ} {f : ℝ → ℝ} (β : ℝ) (hf : Integrable f ν) :
    Integrable (fun ω => gBeta β ω * f ω) ν := by
  refine hf.mono ((gBeta_continuous β).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun ω => by
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (gBeta_bounds β ω).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (gBeta_bounds β ω).2

/-- A general bound for comparison of the weighted and unweighted integrals. -/
theorem compare_duhamel {ν : Measure ℝ} [IsFiniteMeasure ν] (β : ℝ)
    {f : ℝ → ℝ} (hf : Integrable f ν) {C : ℝ}
    (h : ∀ ω, 0 ≤ f ω * (1 - gBeta β ω) ∧ f ω * (1 - gBeta β ω) ≤ C) :
    0 ≤ (∫ ω, f ω ∂ν) - (∫ ω, f ω ∂duhamelMeasure β ν) ∧
      (∫ ω, f ω ∂ν) - (∫ ω, f ω ∂duhamelMeasure β ν) ≤ C * ν.real Set.univ := by
  have hi := hf.sub (integrable_gBeta_mul β hf)
  rw [integral_duhamelMeasure, ← integral_sub hf (integrable_gBeta_mul β hf)]
  have he (ω : ℝ) : f ω - gBeta β ω * f ω = f ω * (1 - gBeta β ω) := by ring
  constructor
  · exact integral_nonneg fun ω => (he ω).symm ▸ (h ω).1
  · apply le_trans (integral_mono hi (integrable_const C) (fun ω => (he ω).le.trans (h ω).2))
    rw [integral_const, smul_eq_mul, mul_comm]

/-- Equation (compareE), with explicit constant one. -/
theorem compareE (β t : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    0 ≤ (∫ ω, kernel t ω ∂ν) - (∫ ω, kernel t ω ∂duhamelMeasure β ν) ∧
      (∫ ω, kernel t ω ∂ν) - (∫ ω, kernel t ω ∂duhamelMeasure β ν) ≤
        β^2 * ν.real Set.univ := by
  refine compare_duhamel β ?_ (kernel_gBeta_error β t)
  refine (integrable_const (t^2)).mono' (kernel_measurable t).aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (kernel_bounds t ω).1]
    exact (kernel_bounds t ω).2

end Hubbard

