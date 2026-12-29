module

public import Hubbard.Motion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The zero-frequency atom (Sections 2.4 and 6.1) -/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
namespace Hubbard

/-- Green–Kubo kernel with the continuous extension at zero frequency. -/
def kernel (t ω : ℝ) : ℝ :=
  if ω = 0 then t ^ 2 else 2 * (1 - Real.cos (t * ω)) / ω ^ 2

theorem kernel_bounds (t ω : ℝ) : 0 ≤ kernel t ω ∧ kernel t ω ≤ t ^ 2 := by
  unfold kernel
  split
  · exact ⟨sq_nonneg _, le_rfl⟩
  · next h =>
      constructor
      · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
          (sq_nonneg _)
      · rw [div_le_iff₀ (sq_pos_of_ne_zero h)]
        linarith [Real.one_sub_sq_div_two_le_cos (x := t * ω)]

lemma kernel_measurable (t : ℝ) : Measurable (kernel t) := by
  unfold kernel
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((measurable_const.mul (measurable_const.sub
      (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)))).div
        (measurable_id.pow_const _))

private lemma kernel_limit (ω : ℝ) :
    Tendsto (fun t => kernel t ω / t ^ 2) atTop (𝓝 (if ω = 0 then 1 else 0)) := by
  by_cases hz : ω = 0
  · rw [ite_eq_left hz]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp [kernel, hz, ht.ne']
  rw [ite_eq_right hz]
  have hu : Tendsto (fun t : ℝ => (4 / ω ^ 2) / t ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  refine squeeze_zero (fun t => div_nonneg (kernel_bounds t ω).1 (sq_nonneg _)) ?_ hu
  intro t
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [kernel, ite_eq_right hz]
  exact div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (t * ω)]) (sq_nonneg _)

/-- The ballistic coefficient of *any* finite positive spectral measure is
exactly its atom at zero, by dominated convergence. -/
theorem ballistic_limit (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Tendsto (fun t : ℝ => (∫ ω, kernel t ω ∂ν) / t ^ 2)
      atTop (𝓝 (ν.real {0})) := by
  let f : ℝ → ℝ := Set.indicator {0} (fun _ => 1)
  have he : (∫ ω, f ω ∂ν) = ν.real {0} := by
    rw [show f = Set.indicator {0} (fun _ : ℝ => (1:ℝ)) from rfl,
        integral_indicator (measurableSet_singleton _), setIntegral_const, smul_eq_mul, mul_one]
  have ht : Tendsto (fun t : ℝ => ∫ ω, kernel t ω / t ^ 2 ∂ν)
      atTop (𝓝 (∫ ω, f ω ∂ν)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun t => ((kernel_measurable t).div_const _).aestronglyMeasurable)
      ?_ (integrable_const _) (Eventually.of_forall fun ω => ?_)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (kernel_bounds t ω).1 (sq_nonneg _))]
        exact (div_le_one (by positivity)).mpr (kernel_bounds t ω).2
    · simpa only [f, Set.indicator, Set.mem_singleton_iff] using kernel_limit ω
  simpa only [integral_div, he] using ht

/-- Section 6.1. The spectral representation and the power saving from
Section 5 are separate hypotheses. No absolute continuity of ν is required. -/
theorem no_drude_atom {D : ℝ → ℝ} (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hspectral : ∀ t : ℝ, 0 < t → tD D t = ∫ ω, kernel t ω ∂ν)
    {C γ : ℝ} (hγ : 0 < γ)
    (hupper : ∀ᶠ t : ℝ in atTop, tD D t ≤ C * t ^ (2 - γ)) :
    ν {0} = 0 := by
  have hu : Tendsto (fun t : ℝ => C * t ^ (-γ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hγ).const_mul C
  have hm : ν.real {0} ≤ 0 := by
    refine le_of_tendsto_of_tendsto (ballistic_limit ν) hu ?_
    filter_upwards [hupper, eventually_gt_atTop (0:ℝ)] with t he ht
    rw [← hspectral t ht, div_le_iff₀ (by positivity)]
    refine he.trans_eq ?_
    rw [Real.rpow_sub ht, Real.rpow_two, Real.rpow_neg ht.le]
    ring
  exact (measureReal_eq_zero_iff (measure_ne_top ν _)).mp (le_antisymm hm measureReal_nonneg)

/-- An explicit finite spectral representation for the Green--Kubo function.

The measure and its finiteness are bundled so later Hubbard-specific results
can state the spectral input without hiding it in a long list of hypotheses.
-/
structure SpectralRepresentation (D : ℝ → ℝ) where
  measure : Measure ℝ
  finite : IsFiniteMeasure measure
  representation : ∀ t : ℝ, 0 < t →
    tD D t = ∫ ω, kernel t ω ∂measure

theorem SpectralRepresentation.no_drude_atom {D : ℝ → ℝ}
    (hν : SpectralRepresentation D) {C γ : ℝ} (hγ : 0 < γ)
    (hupper : ∀ᶠ t : ℝ in atTop, tD D t ≤ C * t ^ (2 - γ)) :
    hν.measure {0} = 0 := by
  letI := hν.finite
  exact Hubbard.no_drude_atom (D := D) hν.measure hν.representation hγ hupper

end Hubbard
