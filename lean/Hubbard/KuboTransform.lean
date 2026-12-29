module

public import Hubbard.LineDuhamel
public import Hubbard.AbelConductivity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# One-sided Fourier response of the infinite Hubbard chain

With damping ε > 0, the real part of the one-sided transform is the
Lorentz broadening of the Duhamel spectrum at every frequency. At zero
frequency we display the Drude pole explicitly, with no assumption that
the measure is absolutely continuous or that the atom vanishes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace Hubbard

theorem duhamelMeasure_even (β : ℝ) {ν : Measure ℝ} (he : ν.map ((-1:ℝ) * ·) = ν) :
    (duhamelMeasure β ν).map ((-1:ℝ) * ·) = duhamelMeasure β ν := by
  have hm : Measurable ((-1:ℝ) * ·) := measurable_const.mul measurable_id
  ext s hs
  rw [Measure.map_apply hm hs, duhamelMeasure, withDensity_apply _ (hm hs),
    withDensity_apply _ hs]
  have h := setLIntegral_map (μ := ν) hs (gBeta_continuous β).measurable.ennreal_ofReal hm
  rw [he] at h
  simpa only [neg_one_mul, gBeta_neg] using h.symm

theorem laplace_cosine_pair {ε : ℝ} (hε : 0 < ε) (ξ ω : ℝ) :
    (∫ t in Set.Ioi (0:ℝ), Real.exp (-ε*t) * Real.cos (t*ξ) * Real.cos (t*ω)) =
      (lorentz ε (ξ-ω) + lorentz ε (ξ+ω))/2 := by
  have he (t : ℝ) : Real.exp (-ε*t) * Real.cos (t*ξ) * Real.cos (t*ω) =
      (Real.exp (-ε*t) * Real.cos (t*(ξ-ω)) +
       Real.exp (-ε*t) * Real.cos (t*(ξ+ω)))/2 := by
    rw [mul_sub, mul_add t ξ ω, ← mul_add, ← Real.two_mul_cos_mul_cos]
    ring
  simp_rw [he]
  rw [integral_div, integral_add (laplace_cosine hε _).1 (laplace_cosine hε _).1,
    (laplace_cosine hε _).2, (laplace_cosine hε _).2]

theorem integrable_damped_pair {ε : ℝ} (hε : 0 < ε) (ξ : ℝ)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun p : ℝ × ℝ =>
      Real.exp (-ε*p.1) * Real.cos (p.1*ξ) * Real.cos (p.1*p.2))
      ((volume.restrict (Set.Ioi 0)).prod ν) := by
  refine (Integrable.comp_fst (integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) 0) ν).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  exact Eventually.of_forall fun p => by
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))

theorem integrable_lorentz_comp {ε : ℝ} (hε : 0 < ε) {ν : Measure ℝ} [IsFiniteMeasure ν]
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable (fun ω => lorentz ε (f ω)) ν := by
  have hm : Measurable (lorentz ε) := by unfold lorentz; fun_prop
  exact (integrable_const (1/ε)).mono' (hm.comp hf.measurable).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (lorentz_bounds hε _).1]
      exact (lorentz_bounds hε _).2)

/-- The real part of the exponentially damped transform on the positive time axis. -/
def dampedCosine (c : ℝ → ℝ) (ε ξ : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0:ℝ), Real.exp (-ε*t) * Real.cos (t*ξ) * c t

theorem dampedCosine_eq_integral {ε : ℝ} (hε : 0 < ε) (ξ : ℝ)
    {ν : Measure ℝ} [IsFiniteMeasure ν] (he : ν.map ((-1:ℝ) * ·) = ν) :
    dampedCosine (cosineCorrelation ν) ε ξ = ∫ ω, lorentz ε (ξ-ω) ∂ν := by
  have hm := integrable_lorentz_comp (ν := ν) hε
    (show Continuous (fun ω => ξ-ω) by fun_prop)
  have hp := integrable_lorentz_comp (ν := ν) hε
    (show Continuous (fun ω => ξ+ω) by fun_prop)
  have hsym : (∫ ω, lorentz ε (ξ+ω) ∂ν) = ∫ ω, lorentz ε (ξ-ω) ∂ν := by
    have hi := integral_map (μ := ν)
      (show Measurable ((-1:ℝ) * ·) from measurable_const.mul measurable_id).aemeasurable
      (show AEStronglyMeasurable (fun ω => lorentz ε (ξ-ω)) (ν.map ((-1:ℝ) * ·)) by
        rw [he]
        exact hm.aestronglyMeasurable)
    rw [he] at hi
    simpa only [neg_one_mul, sub_neg_eq_add] using hi.symm
  unfold dampedCosine cosineCorrelation
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (integrable_damped_pair hε ξ ν)]
  simp_rw [laplace_cosine_pair hε]
  rw [integral_div, integral_add hm hp, hsym]
  ring


/-- The complex one-sided transform uses the convention exp((-ε+iξ)t). -/
def dampedFourier (c : ℝ → ℝ) (ε ξ t : ℝ) : ℂ :=
  Complex.exp ((⟨-ε, ξ⟩ : ℂ) * t) * (c t : ℂ)

theorem integrable_dampedFourier (ν : Measure ℝ) [IsFiniteMeasure ν]
    {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    IntegrableOn (dampedFourier (cosineCorrelation ν) ε ξ) (Set.Ioi 0) := by
  have hc : Continuous (dampedFourier (cosineCorrelation ν) ε ξ) :=
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.const_mul (⟨-ε, ξ⟩ : ℂ))).mul
      (Complex.continuous_ofReal.comp (continuous_cosineCorrelation ν))
  have hb (t : ℝ) : ‖cosineCorrelation ν t‖ ≤ ν.real Set.univ := by
    simpa only [one_mul, cosineCorrelation] using norm_integral_le_of_norm_le_const
      (μ := ν) (f := fun ω => Real.cos (t*ω)) (C := 1)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) 0).mul_const
    (ν.real Set.univ)).mono' hc.aestronglyMeasurable ?_
  exact Eventually.of_forall fun t => by
    rw [dampedFourier, norm_mul, Complex.norm_real, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (hb t) (Real.exp_pos _).le

theorem dampedCosine_eq_re (ν : Measure ℝ) [IsFiniteMeasure ν]
    {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    dampedCosine (cosineCorrelation ν) ε ξ =
      (∫ t in Set.Ioi (0:ℝ), dampedFourier (cosineCorrelation ν) ε ξ t).re := by
  have h := integral_re (integrable_dampedFourier ν hε ξ)
  simp only [RCLike.re_to_complex, dampedFourier,
    Complex.exp_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_add, sub_zero] at h
  simpa only [dampedCosine, dampedFourier, mul_comm ξ] using h

namespace Line
variable (p : Model) (q : Channel)

/-- Kubo response defined by the time integral of the actual Hubbard correlation. -/
def kuboResponse (a ε ξ : ℝ) : ℝ := p.β * a^2 * dampedCosine (totalDuhamel p q) ε ξ

theorem kuboResponse_fourier (hβ : 0 < p.β) (a : ℝ) {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    IntegrableOn (dampedFourier (totalDuhamel p q) ε ξ) (Set.Ioi 0) ∧
      kuboResponse p q a ε ξ = p.β * a^2 *
        (∫ t in Set.Ioi (0:ℝ), dampedFourier (totalDuhamel p q) ε ξ t).re := by
  let _ := (currentBochner p q).finite
  rw [kuboResponse, totalDuhamel_eq p q hβ, dampedCosine_eq_re _ hε ξ]
  exact ⟨integrable_dampedFourier _ hε ξ, rfl⟩

theorem kuboResponse_eq (hβ : 0 < p.β) (a : ℝ) {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    kuboResponse p q a ε ξ =
      p.β * a^2 * ∫ ω, lorentz ε (ξ - ω) ∂duhamelMeasure p.β (currentBochner p q).measure := by
  let _ := (currentBochner p q).finite
  rw [kuboResponse, totalDuhamel_eq p q hβ,
    dampedCosine_eq_integral hε ξ (duhamelMeasure_even p.β (currentBochner_even p q))]

theorem kuboResponse_zero (hβ : 0 < p.β) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    kuboResponse p q a ε 0 =
      regularConductivity p.β a (currentBochner p q).measure ε +
        p.β * a^2 * (currentBochner p q).measure.real {0} / ε := by
  let _ := (currentBochner p q).finite
  rw [kuboResponse_eq p q hβ a hε, regularConductivity_add_pole _ _ _ hε]
  simp only [zero_sub, lorentz, neg_sq]

theorem kuboResponse_error (hβ : 0 < p.β) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |kuboResponse p q a ε 0 - p.β * a^2 / 2 * abel (lineDiffusion p q) ε| ≤
      kuboErrorConstant p.β a (currentBochner p q).measure * ε := by
  let h : SpectralRepresentation (lineDiffusion p q) :=
    ⟨(currentBochner p q).measure, (currentBochner p q).finite,
      fun t ht => (line_green_kubo p q t).trans ((currentBochner p q).kernel_representation t ht)⟩
  rw [kuboResponse_zero p q hβ a hε]
  exact h.kubo_error_with_pole hβ a hε

end Line
end Hubbard

