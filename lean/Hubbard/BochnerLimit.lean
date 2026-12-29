module

public import Hubbard.Spectral
public import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic.FieldSimp

/-!
# Closedness of finite positive cosine transforms

Reflecting a measure and adding its reflection eliminates the sine term
in the characteristic function. Normalization and Lévy tightness reduce
existence of the limit measure to Prokhorov compactness. No fixed-mass
hypothesis is needed, since convergence at time zero controls the masses.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped NNReal ENNReal

namespace Hubbard

lemma cosineCorrelation_zero (ν : Measure ℝ) :
    cosineCorrelation ν 0 = ν.real Set.univ := by
  simp [cosineCorrelation]

lemma charFun_re_cosine (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    (charFun ν t).re = cosineCorrelation ν t := by
  have h : Integrable (fun x : ℝ => Complex.exp (t * x * Complex.I)) ν := by
    refine ((innerProbChar t).integrable ν).congr (Eventually.of_forall fun x => ?_)
    simp [innerProbChar_apply]
  rw [charFun_apply_real, cosineCorrelation]
  change RCLike.re (∫ x : ℝ, Complex.exp (t * x * Complex.I) ∂ν) = _
  rw [← integral_re h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (Complex.exp (t * x * Complex.I)).re = _
  rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

namespace CosineLimit

/-- Normalizing after reflection preserves all cosine moments up to
the original mass, even when that mass is zero. -/
def symm (ν : Measure ℝ) [IsFiniteMeasure ν] : FiniteMeasure ℝ :=
  ⟨ν + ν.map ((-1 : ℝ) * ·), inferInstance⟩

theorem charFun_symm (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) :
    charFun (symm ν) t = ((2 * cosineCorrelation ν t : ℝ) : ℂ) := by
  have ha (μ : Measure ℝ) [IsFiniteMeasure μ] :
      charFun (ν + μ) t = charFun ν t + charFun μ t := by
    simp only [charFun_eq_integral_innerProbChar]
    exact integral_add_measure ((innerProbChar t).integrable ν) ((innerProbChar t).integrable μ)
  change charFun (ν + ν.map ((-1 : ℝ) * ·)) t = _
  rw [ha, charFun_map_mul, neg_one_mul, charFun_neg, Complex.add_conj, charFun_re_cosine]

theorem charFun_normalize (μ : FiniteMeasure ℝ) (t : ℝ) :
    charFun μ t = ((μ.mass : ℝ) : ℂ) * charFun μ.normalize t := by
  have he : (μ : Measure ℝ) = μ.mass • (μ.normalize : Measure ℝ) := by
    simpa only [FiniteMeasure.toMeasure_smul] using!
      congrArg FiniteMeasure.toMeasure μ.self_eq_mass_smul_normalize
  rw [he, charFun_apply, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  rfl

theorem charFun_normalized_symm (ν : Measure ℝ) [IsFiniteMeasure ν] {t : ℝ}
    (h : 0 < cosineCorrelation ν 0) :
    charFun (symm ν).normalize t = ((cosineCorrelation ν t / cosineCorrelation ν 0 : ℝ) : ℂ) := by
  have h0 := charFun_normalize (symm ν) 0
  rw [charFun_symm, charFun_zero] at h0
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, Complex.ofReal_one, mul_one] at h0
  have ht := charFun_normalize (symm ν) t
  rw [charFun_symm, ← h0] at ht
  have hn : (cosineCorrelation ν 0 : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  push_cast at ht ⊢
  apply mul_left_cancel₀ (show (2:ℂ) * cosineCorrelation ν 0 ≠ 0 by exact mul_ne_zero two_ne_zero hn)
  rw [← ht]
  field_simp

/-- Lévy tightness and subsequence compactness yield an actual probability
law when the pointwise limit is continuous at the origin. -/
theorem exists_probability_measure {μ : ℕ → ProbabilityMeasure ℝ} {g : ℝ → ℂ}
    (hg : ContinuousAt g 0)
    (ht : ∀ t, Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (g t))) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ t, charFun ν t = g t := by
  have hti := isTightMeasureSet_of_tendsto_charFun
    (μ := fun n => (μ n : Measure ℝ)) hg ht
  have hcompact : IsCompact (closure (Set.range μ)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa using! hti)
  obtain ⟨ν, _, σ, hσ, hν⟩ := hcompact.tendsto_subseq
    (x := μ) (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨ν, fun t => tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hν t) ?_⟩
  exact (ht t).comp hσ.tendsto_atTop

end CosineLimit

/-- A pointwise limit of finite positive cosine transforms which is
continuous at zero is a finite positive cosine transform. The measure is
constructed with real characteristic function, including the zero-mass case. -/
theorem exists_charFun_of_cosine_limit {c : ℝ → ℝ} (hc : ContinuousAt c 0)
    (ν : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (ν n)]
    (ht : ∀ t, Tendsto (fun n => cosineCorrelation (ν n) t) atTop (𝓝 (c t))) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, charFun μ t = (c t : ℂ) := by
  have hbound (t : ℝ) : |c t| ≤ c 0 := by
    refine le_of_tendsto_of_tendsto (ht t).abs (ht 0) (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [← charFun_re_cosine, cosineCorrelation_zero]
    exact (Complex.abs_re_le_norm _).trans (norm_charFun_le _)
  rcases (abs_nonneg _ |>.trans (hbound 0)).eq_or_lt with h0 | h0
  · refine ⟨0, inferInstance, fun t => ?_⟩
    have hct : c t = 0 := abs_nonpos_iff.mp ((hbound t).trans h0.ge)
    simp [hct]
  let μ : ℕ → ProbabilityMeasure ℝ := fun n => (CosineLimit.symm (ν n)).normalize
  let g : ℝ → ℂ := fun t => (c t / c 0 : ℝ)
  have hg : ContinuousAt g 0 :=
    Complex.continuous_ofReal.continuousAt.comp (hc.div_const (c 0))
  have hp (t : ℝ) : Tendsto (fun n => charFun (μ n) t) atTop (𝓝 (g t)) := by
    refine ((Complex.continuous_ofReal.tendsto _).comp
      ((ht t).div (ht 0) h0.ne')).congr' ?_
    filter_upwards [(ht 0).eventually (lt_mem_nhds h0)] with n hn
    exact (CosineLimit.charFun_normalized_symm (t := t) (ν n) hn).symm
  obtain ⟨ρ, hρ⟩ := CosineLimit.exists_probability_measure hg hp
  let M : ℝ≥0 := ⟨c 0, h0.le⟩
  refine ⟨M • (ρ : Measure ℝ), inferInstance, fun t => ?_⟩
  rw [charFun_apply, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul,
    ← charFun_apply, hρ]
  change (c 0 : ℂ) * ((c t / c 0 : ℝ) : ℂ) = _
  rw [← Complex.ofReal_mul, mul_div_cancel₀ _ h0.ne']

theorem exists_measure_of_cosine_limit {c : ℝ → ℝ} (hc : ContinuousAt c 0)
    (ν : ℕ → Measure ℝ) [∀ n, IsFiniteMeasure (ν n)]
    (ht : ∀ t, Tendsto (fun n => cosineCorrelation (ν n) t) atTop (𝓝 (c t))) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, c t = cosineCorrelation μ t := by
  obtain ⟨μ, hμ, h⟩ := exists_charFun_of_cosine_limit hc ν ht
  refine ⟨μ, hμ, fun t => ?_⟩
  rw [← charFun_re_cosine, h, Complex.ofReal_re]

/-- The number and values of the frequencies may vary arbitrarily with n. -/
theorem exists_charFun_of_finite_limit {c : ℝ → ℝ} (hc : Continuous c)
    (N : ℕ → ℕ) (w ω : ℕ → ℕ → ℝ) (hw : ∀ n m, 0 ≤ w n m)
    (ht : ∀ t, Tendsto (fun n => ∑ m ∈ Finset.range (N n),
      w n m * Real.cos (ω n m * t)) atTop (𝓝 (c t))) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, charFun μ t = (c t : ℂ) := by
  let ν : ℕ → Measure ℝ := fun n => finiteCosineMeasure
    (fun i : Fin (N n) => (⟨w n i, hw n i⟩ : ℝ≥0)) (fun i => ω n i)
  let (n : ℕ) : IsFiniteMeasure (ν n) := finiteCosineMeasure_finite _ _
  refine exists_charFun_of_cosine_limit hc.continuousAt ν (fun t => (ht t).congr ?_)
  intro n
  refine Eq.trans ?_ (cosineCorrelation_finite
    (fun i : Fin (N n) => (⟨w n i, hw n i⟩ : ℝ≥0)) (fun i => ω n i) t).symm
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (ω n i) t]; rfl

theorem exists_measure_of_finite_limit {c : ℝ → ℝ} (hc : Continuous c)
    (N : ℕ → ℕ) (w ω : ℕ → ℕ → ℝ) (hw : ∀ n m, 0 ≤ w n m)
    (ht : ∀ t, Tendsto (fun n => ∑ m ∈ Finset.range (N n),
      w n m * Real.cos (ω n m * t)) atTop (𝓝 (c t))) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, c t = cosineCorrelation μ t := by
  obtain ⟨μ, hμ, h⟩ := exists_charFun_of_finite_limit hc N w ω hw ht
  refine ⟨μ, hμ, fun t => ?_⟩
  rw [← charFun_re_cosine, h, Complex.ofReal_re]

end Hubbard

