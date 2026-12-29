module

public import Hubbard.BochnerLimit
public import Hubbard.BochnerApprox
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Bochner's theorem for real stationary correlations

Nonnegative finite Fourier approximations and tightness give a finite
spectral measure. Fubini's theorem and an explicit primitive of the
triangularly weighted cosine give its integrated Green–Kubo kernel,
including the zero-frequency contribution.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace Hubbard

variable {c : ℝ → ℝ}

/-- An even finite measure has no sine contribution. -/
theorem charFun_eq_cosine_of_even {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hs : μ.map ((-1 : ℝ) * ·) = μ) (t : ℝ) :
    charFun μ t = (cosineCorrelation μ t : ℂ) := by
  have h : starRingEnd ℂ (charFun μ t) = charFun μ t := by
    rw [← charFun_neg, ← neg_one_mul, ← charFun_map_mul, hs]
  apply Complex.ext
  · rw [Complex.ofReal_re, charFun_re_cosine]
  · have hi := congrArg Complex.im h
    rw [Complex.conj_im] at hi
    rw [Complex.ofReal_im]
    linarith

/-- Symmetry fixes the ambiguity of a cosine transform under reflection. -/
theorem PositiveCorrelation.bochner_unique_even (h : PositiveCorrelation c) (hc : Continuous c) :
    ∃! μ : Measure ℝ, IsFiniteMeasure μ ∧ μ.map ((-1 : ℝ) * ·) = μ ∧
      ∀ t, c t = cosineCorrelation μ t := by
  obtain ⟨N, w, ω, hw, _, ht⟩ := h.finite_approx hc
  obtain ⟨μ, hμ, hchar⟩ := exists_charFun_of_finite_limit hc N w ω hw ht
  have he : μ.map ((-1 : ℝ) * ·) = μ := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_map_mul, neg_one_mul, hchar, h.even, hchar]
  refine ⟨μ, ⟨hμ, he, fun t => ?_⟩, ?_⟩
  · rw [← charFun_re_cosine, hchar, Complex.ofReal_re]
  · rintro ν ⟨hν, hs, hv⟩
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_eq_cosine_of_even hs, hchar, hv]

/-- Continuous, real, even positive definite functions on the line are
cosine transforms of finite positive measures. -/
theorem PositiveCorrelation.bochner (h : PositiveCorrelation c) (hc : Continuous c) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, c t = cosineCorrelation μ t := by
  obtain ⟨μ, ⟨hμ, _, hm⟩, _⟩ := h.bochner_unique_even hc
  exact ⟨μ, hμ, hm⟩

/-- The measure and its representation come from the proved theorem. -/
def PositiveCorrelation.bochnerInput (h : PositiveCorrelation c) (hc : Continuous c) :
    BochnerInput c where
  continuous := hc
  positive := h
  measure := (h.bochner_unique_even hc).exists.choose
  finite := (h.bochner_unique_even hc).exists.choose_spec.1
  correlation_representation := (h.bochner_unique_even hc).exists.choose_spec.2.2

theorem PositiveCorrelation.bochnerInput_even (h : PositiveCorrelation c) (hc : Continuous c) :
    (h.bochnerInput hc).measure.map ((-1 : ℝ) * ·) = (h.bochnerInput hc).measure :=
  (h.bochner_unique_even hc).exists.choose_spec.2.1

theorem BochnerInput.mass (h : BochnerInput c) : h.measure.real Set.univ = c 0 := by
  rw [h.correlation_representation, cosineCorrelation_zero]

theorem integral_triangle_cos (t ω : ℝ) :
    (∫ s in (0:ℝ)..t, (2 * (t-s)) * Real.cos (s * ω)) = kernel t ω := by
  have hi : IntervalIntegrable (fun s => (2 * (t-s)) * Real.cos (s*ω)) volume 0 t :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  by_cases hω : ω = 0
  · have hd (s : ℝ) : HasDerivAt (fun s => 2 * t * s - s^2)
        ((2 * (t-s)) * Real.cos (s*ω)) s := by
      refine (((hasDerivAt_id' s).const_mul (2*t)).sub ((hasDerivAt_id' s).pow 2)).congr_deriv ?_
      simp only [hω, mul_zero, Real.cos_zero, Nat.cast_ofNat]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi, kernel, ite_eq_left hω]
    ring
  · have hd (s : ℝ) : HasDerivAt
        (fun s => 2 * ((t-s) * Real.sin (s*ω) / ω - Real.cos (s*ω) / ω^2))
        ((2 * (t-s)) * Real.cos (s*ω)) s := by
      have hmul := (hasDerivAt_id' s).mul_const ω
      refine (((((hasDerivAt_id' s).const_sub t).mul hmul.sin).div_const ω).sub
        (hmul.cos.div_const (ω^2))).const_mul 2 |>.congr_deriv ?_
      field_simp
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi, kernel, ite_eq_right hω,
      zero_mul, Real.sin_zero, Real.cos_zero]
    ring

/-- Fubini applies to the full time-frequency product, since its integrand
is bounded on every finite time interval independently of frequency. -/
theorem dbl_cosineCorrelation (ν : Measure ℝ) [IsFiniteMeasure ν] (t : ℝ) (ht : 0 ≤ t) :
    2 * dbl (cosineCorrelation ν) t = ∫ ω, kernel t ω ∂ν := by
  let F (s ω : ℝ) := (2 * (t-s)) * Real.cos (s*ω)
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc 0 t)).prod ν) := by
    rw [Set.uIoc_of_le ht]
    have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry; fun_prop
    refine (integrable_const (2*t)).mono' hc.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := t)))] with x hx
    change ‖(2 * (t - x.1)) * Real.cos (x.1 * x.2)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2))]
    exact (mul_le_of_le_one_right (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2))
      (Real.abs_cos_le_one _)).trans (by linarith [hx.1])
  have hc := continuous_cosineCorrelation ν
  have htri : 2 * dbl (cosineCorrelation ν) t = ∫ s in (0:ℝ)..t, ∫ ω, F s ω ∂ν := by
    unfold F
    simp_rw [MeasureTheory.integral_const_mul]
    rw [dbl, ← intervalIntegral.integral_const_mul t,
      ← intervalIntegral.integral_sub (hc.const_mul t |>.intervalIntegrable 0 t)
        ((show Continuous (fun s => s * cosineCorrelation ν s) from
          continuous_id.mul hc).intervalIntegrable 0 t),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    unfold cosineCorrelation
    ring
  rw [htri, intervalIntegral_integral_swap hi]
  exact integral_congr_ae (Eventually.of_forall fun ω => integral_triangle_cos t ω)

theorem BochnerInput.kernel_representation (h : BochnerInput c) (t : ℝ) (ht : 0 < t) :
    2 * dbl c t = ∫ ω, kernel t ω ∂h.measure := by
  let _ := h.finite
  exact (congrArg (fun f => 2 * dbl f t) (funext h.correlation_representation)).trans
    (dbl_cosineCorrelation h.measure t ht.le)

def PositiveCorrelation.spectralRepresentation (h : PositiveCorrelation c) (hc : Continuous c) :
    CorrelationSpectralRepresentation c :=
  (h.bochnerInput hc).toCorrelationSpectralRepresentation (h.bochnerInput hc).kernel_representation

/-- No spectral input is needed for an isometric orbit. -/
def Orbit.spectralRepresentation {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {j : ℝ → V} (h : Orbit j) :
    OrbitSpectralRepresentation j :=
  ⟨h, (OrbitSpectralRepresentation.positive_of_orbit h).spectralRepresentation
    h.correlation_continuous⟩

end Hubbard

