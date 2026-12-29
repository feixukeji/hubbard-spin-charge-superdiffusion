module

public import Hubbard.Drude
public import Hubbard.GreenKubo
public import Hubbard.FiniteDuhamel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Spectral interfaces for the infinite chain

The finite Hubbard files prove the Green--Kubo identities and the normalized
Duhamel product.  The passage to an infinite thermal state is represented here
by explicit data.  The definitions keep the spectral measure, its finiteness,
and the two representations visible, so later results do not silently turn an
infinite-volume input into an axiom.

Mathlib v4.36 contains characteristic-function and Fourier-integral APIs, but it
does not expose a converse Bochner--Herglotz theorem for continuous positive
definite functions on `ℝ`.  `BochnerInput` below therefore isolates that missing
functional-analytic input as data.  No project axiom is introduced.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory intervalIntegral
open scoped ENNReal BigOperators
namespace Hubbard

/-- The cosine transform of a finite real spectral measure. -/
def cosineCorrelation (ν : Measure ℝ) (t : ℝ) : ℝ :=
  ∫ ω, Real.cos (t * ω) ∂ν

lemma continuous_cosineCorrelation (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Continuous (cosineCorrelation ν) := by
  apply continuous_iff_continuousAt.2
  intro t
  unfold cosineCorrelation
  refine MeasureTheory.tendsto_integral_filter_of_norm_le_const (μ := ν) ?_ ?_ ?_
  · exact Eventually.of_forall fun s =>
      (Real.continuous_cos.measurable.comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
  · refine ⟨1, Eventually.of_forall fun s => Eventually.of_forall fun ω => ?_⟩
    rw [Real.norm_eq_abs]
    exact (Real.abs_cos_le_one _).trans (by norm_num)
  · exact Eventually.of_forall fun ω =>
      (Real.continuous_cos.continuousAt.comp
        (continuousAt_id.mul continuousAt_const))

/-- A positive-definite real correlation function in the form used by the
Green--Kubo argument. -/
structure PositiveCorrelation (c : ℝ → ℝ) : Prop where
  even : ∀ t : ℝ, c (-t) = c t
  gram_nonneg : ∀ {ι : Type} (S : Finset ι) (a s : ι → ℝ),
    0 ≤ ∑ i ∈ S, ∑ k ∈ S, a i * a k * c (s i - s k)

/-! ### Explicit finite positive spectral measures

The following construction gives a completely concrete subclass of
`BochnerInput`.  A finite nonnegative sum of Dirac masses has a cosine
correlation which is continuous and positive definite.  This is useful for
finite-frequency truncations of a spectral measure and does not use a converse
Bochner theorem.
-/

lemma gram_cos_nonneg {α : Type} (S : Finset α) (a s : α → ℝ) (ω : ℝ) :
    0 ≤ ∑ j ∈ S, ∑ k ∈ S, a j * a k * Real.cos ((s j - s k) * ω) := by
  have heq :
      (∑ j ∈ S, ∑ k ∈ S, a j * a k * Real.cos ((s j - s k) * ω)) =
        (∑ j ∈ S, a j * Real.cos (ω * s j)) ^ 2 +
          (∑ j ∈ S, a j * Real.sin (ω * s j)) ^ 2 := by
    simp_rw [show ∀ j k, (s j - s k) * ω = ω * s j - ω * s k by intro j k; ring,
      Real.cos_sub, mul_add]
    simp only [pow_two]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    simp only [Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      ring
    · apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro k hk
      ring
  rw [heq]
  positivity

def finiteCosineMeasure {ι : Type} [Fintype ι]
    (w : ι → NNReal) (ω : ι → ℝ) : Measure ℝ :=
  Measure.sum (fun i => (w i : ℝ≥0∞) • Measure.dirac (ω i))

instance finiteCosineMeasure_finite {ι : Type} [Fintype ι]
    (w : ι → NNReal) (ω : ι → ℝ) : IsFiniteMeasure (finiteCosineMeasure w ω) := by
  constructor
  rw [finiteCosineMeasure, Measure.sum_fintype]
  simp [ENNReal.sum_lt_top]

lemma finiteCosineMeasure_integral {ι : Type} [Fintype ι]
    (w : ι → NNReal) (ω : ι → ℝ) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂finiteCosineMeasure w ω) = ∑ i, (w i : ℝ) * f (ω i) := by
  classical
  rw [finiteCosineMeasure, Measure.sum_fintype]
  rw [integral_finsetSum_measure]
  · simp [integral_dirac, NNReal.smul_def, smul_eq_mul]
  · intro i hi
    exact (integrable_dirac (by simp)).smul_measure_nnreal

lemma cosineCorrelation_finite {ι : Type} [Fintype ι]
    (w : ι → NNReal) (ω : ι → ℝ) (t : ℝ) :
    cosineCorrelation (finiteCosineMeasure w ω) t =
      ∑ i, (w i : ℝ) * Real.cos (t * ω i) := by
  rw [cosineCorrelation]
  apply finiteCosineMeasure_integral
  fun_prop

lemma finite_cosine_continuous {ι : Type} [Fintype ι]
    (w : ι → NNReal) (ω : ι → ℝ) :
    Continuous (fun t : ℝ => ∑ i, (w i : ℝ) * Real.cos (t * ω i)) := by
  fun_prop

lemma finite_cosine_positive {ι : Type} [Fintype ι]
    (w : ι → NNReal) (ω : ι → ℝ) :
    PositiveCorrelation (fun t : ℝ => ∑ i, (w i : ℝ) * Real.cos (t * ω i)) := by
  refine ⟨?_, ?_⟩
  · intro t
    apply Finset.sum_congr rfl
    intro i hi
    simp [Real.cos_neg, mul_comm]
  · intro α S a s
    have hnonneg : ∀ i, 0 ≤ (w i : ℝ) *
        ∑ j ∈ S, ∑ k ∈ S, a j * a k * Real.cos ((s j - s k) * ω i) := by
      intro i
      exact mul_nonneg (NNReal.coe_nonneg _) (gram_cos_nonneg S a s (ω i))
    have hsum : 0 ≤ ∑ i, (w i : ℝ) *
        ∑ j ∈ S, ∑ k ∈ S, a j * a k * Real.cos ((s j - s k) * ω i) := by
      exact Finset.sum_nonneg fun i hi => hnonneg i
    calc
      0 ≤ ∑ i, (w i : ℝ) *
          ∑ j ∈ S, ∑ k ∈ S, a j * a k * Real.cos ((s j - s k) * ω i) := hsum
      _ = ∑ j ∈ S, ∑ k ∈ S, a j * a k *
          (∑ i, (w i : ℝ) * Real.cos ((s j - s k) * ω i)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k hk
        apply Finset.sum_congr rfl
        intro i hi
        ring

/-- The Bochner--Herglotz input kept explicit.  The existence of `measure` and
`correlation_representation` is the step that is not supplied by the current
Mathlib API. -/
structure BochnerInput (c : ℝ → ℝ) where
  continuous : Continuous c
  positive : PositiveCorrelation c
  measure : Measure ℝ
  finite : IsFiniteMeasure measure
  correlation_representation : ∀ t : ℝ,
    c t = cosineCorrelation measure t

/-- Construct a `BochnerInput` from a finite nonnegative atomic spectrum. -/
def finite_cosine_bochnerInput {ι : Type} [Fintype ι]
    (w : ι → NNReal) (ω : ι → ℝ) :
    BochnerInput (fun t : ℝ => ∑ i, (w i : ℝ) * Real.cos (t * ω i)) := by
  refine
    { continuous := finite_cosine_continuous w ω
      positive := finite_cosine_positive w ω
      measure := finiteCosineMeasure w ω
      finite := inferInstance
      correlation_representation := ?_ }
  intro t
  exact (cosineCorrelation_finite w ω t).symm

/-- A spectral representation of a stationary current correlation.  The
measure and finiteness are bundled.  `kernel_representation` is the integrated
Green--Kubo form, while `correlation_representation` records the corresponding
cosine transform. -/
structure CorrelationSpectralRepresentation (c : ℝ → ℝ) where
  measure : Measure ℝ
  finite : IsFiniteMeasure measure
  correlation_representation : ∀ t : ℝ,
    c t = cosineCorrelation measure t
  positive : PositiveCorrelation c
  kernel_representation : ∀ t : ℝ, 0 < t →
    2 * dbl c t = ∫ ω, kernel t ω ∂measure

namespace BochnerInput

variable {c : ℝ → ℝ}

/-- Add the integrated Green--Kubo identity to a `BochnerInput`. -/
def toCorrelationSpectralRepresentation (h : BochnerInput c)
    (hk : ∀ t : ℝ, 0 < t → 2 * dbl c t = ∫ ω, kernel t ω ∂h.measure) :
    CorrelationSpectralRepresentation c :=
  { measure := h.measure
    finite := h.finite
    correlation_representation := h.correlation_representation
    positive := h.positive
    kernel_representation := hk }

end BochnerInput

/-- A correlation spectral representation gives the `Drude` representation for
any diffusion function whose Green--Kubo identity is supplied. -/
def CorrelationSpectralRepresentation.toDrude {c D : ℝ → ℝ}
    (h : CorrelationSpectralRepresentation c)
    (hD : ∀ t : ℝ, 0 < t → tD D t = 2 * dbl c t) :
    SpectralRepresentation D := by
  letI := h.finite
  refine
    { measure := h.measure
      finite := h.finite
      representation := ?_ }
  intro t ht
  calc
    tD D t = 2 * dbl c t := hD t ht
    _ = ∫ ω, kernel t ω ∂h.measure := h.kernel_representation t ht

/-- The trajectory-specific form of a spectral representation. -/
structure OrbitSpectralRepresentation {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (j : ℝ → V) where
  orbit : Orbit j
  spectral : CorrelationSpectralRepresentation (correlation j)

namespace OrbitSpectralRepresentation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {j : ℝ → V} [CompleteSpace V]

/-- Orbit positivity and evenness are the elementary Hilbert-space parts of the
spectral input. -/
lemma positive_of_orbit (h : Orbit j) : PositiveCorrelation (correlation j) := by
  refine ⟨h.correlation_even, ?_⟩
  intro ι S a s
  exact h.correlation_gram_nonneg S a s

/-- Build an orbit spectral representation from an orbit and a Bochner input.
The kernel identity remains a separate explicit hypothesis. -/
def of (hOrbit : Orbit j) (hBochner : BochnerInput (correlation j))
    (hk : ∀ t : ℝ, 0 < t →
      2 * dbl (correlation j) t = ∫ ω, kernel t ω ∂hBochner.measure) :
    OrbitSpectralRepresentation j :=
  { orbit := hOrbit
    spectral := hBochner.toCorrelationSpectralRepresentation hk }

/-- A trajectory spectral representation gives the `Drude` representation of
its diffusion coefficient, using the finite Green--Kubo identity already
proved in `GreenKubo.lean`. -/
def toDrude (h : OrbitSpectralRepresentation j) : SpectralRepresentation (diffusion j) := by
  apply CorrelationSpectralRepresentation.toDrude h.spectral
  intro t ht
  exact h.orbit.green_kubo_diffusion t

end OrbitSpectralRepresentation

/-- The normalized scalar Duhamel multiplier.  It is the scalar analogue of
`Thermal.duhamel`: the imaginary-time exponential is integrated over one
thermal interval and divided by the inverse temperature. -/
def duhamelMultiplier (β ω : ℝ) : ℝ :=
  if β = 0 then 0 else (β⁻¹) * ∫ u in (0 : ℝ)..β, Real.exp (-u * ω)

@[simp] lemma duhamelMultiplier_zero (ω : ℝ) : duhamelMultiplier 0 ω = 0 := by
  simp [duhamelMultiplier]

lemma duhamelMultiplier_at_zero {β : ℝ} (hβ : β ≠ 0) :
    duhamelMultiplier β 0 = 1 := by
  rw [duhamelMultiplier, ite_eq_right hβ]
  simp [hβ]

lemma duhamelMultiplier_nonneg {β ω : ℝ} (hβ : 0 < β) :
    0 ≤ duhamelMultiplier β ω := by
  rw [duhamelMultiplier, ite_eq_right hβ.ne']
  have hnonneg : ∀ u ∈ Set.Icc (0 : ℝ) β, 0 ≤ Real.exp (-u * ω) := by
    intro u hu
    exact le_of_lt (Real.exp_pos _)
  have hi : 0 ≤ ∫ u in (0 : ℝ)..β, Real.exp (-u * ω) := by
    exact intervalIntegral.integral_nonneg hβ.le hnonneg
  exact mul_nonneg (inv_nonneg.mpr hβ.le) hi

/-- A finite-volume Duhamel spectral input.  The matrix Duhamel product is
available through `Thermal.duhamel`; this structure records the scalar
frequency multiplier used when a finite spectral decomposition is taken. -/
structure FiniteDuhamelSpectralInput where
  β : ℝ
  hβ : 0 < β
  multiplier : ℝ → ℝ := duhamelMultiplier β
  nonneg : ∀ ω, 0 ≤ multiplier ω
  zero_frequency : multiplier 0 = 1

lemma finiteDuhamelSpectralInput_of_pos (β : ℝ) (hβ : 0 < β) :
    ∃ h : FiniteDuhamelSpectralInput,
      h.β = β ∧ h.multiplier = duhamelMultiplier β := by
  let h : FiniteDuhamelSpectralInput :=
    { β := β
      hβ := hβ
      multiplier := duhamelMultiplier β
      nonneg := fun ω => duhamelMultiplier_nonneg hβ
      zero_frequency := duhamelMultiplier_at_zero hβ.ne' }
  exact ⟨h, rfl, rfl⟩

end Hubbard
