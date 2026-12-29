module

public import Hubbard.DuhamelMeasure
public import Hubbard.KMSIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Duhamel identity from the KMS condition

A single mode is the sum of the two opposite-frequency exponentials
with Boltzmann weights. Both real boundary values are the same cosine.
Real boundary uniqueness identifies the real part of an arbitrary KMS
autocorrelation with this spectral superposition. Its vertical average
then yields the factor gβ without any finite-volume ansatz.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace Hubbard.Line

/-- A detailed-balance pair of frequencies, normalized to one at time zero. -/
def kmsMode (β ω : ℝ) (z : ℂ) : ℂ :=
  (Complex.exp ((z * Complex.I) * ω) +
    Complex.exp ((-(β : ℂ) - z * Complex.I) * ω)) /
      ((↑(1 + Real.exp (-β*ω)) : ℂ))

theorem kmsMode_continuous (β : ℝ) : Continuous (Function.uncurry (kmsMode β)) := by
  unfold Function.uncurry kmsMode
  refine Continuous.div (by fun_prop) (by fun_prop) ?_
  intro x
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem kmsMode_differentiable (β ω : ℝ) : Differentiable ℂ (kmsMode β ω) := by
  unfold kmsMode
  fun_prop

private theorem weight_bound {β u : ℝ} (hu : u ∈ Set.Icc 0 β) (ω : ℝ) :
    Real.exp (-u*ω) ≤ 1 + Real.exp (-β*ω) := by
  rcases le_total ω 0 with h | h
  · apply le_trans _ (le_add_of_nonneg_left zero_le_one)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg hu.2) h)
  · apply le_trans _ (le_add_of_nonneg_right (Real.exp_pos _).le)
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1) h)

theorem kmsMode_bound (β ω : ℝ) (z : ℂ) (hz : z ∈ closedStrip β) :
    ‖kmsMode β ω z‖ ≤ 2 := by
  have hp : 0 < 1 + Real.exp (-β*ω) := by positivity
  rw [kmsMode, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, div_le_iff₀ hp]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_exp, Complex.norm_exp, two_mul]
  simp only [Complex.mul_re, Complex.sub_re, Complex.neg_re, Complex.I_im, Complex.I_re,
    Complex.ofReal_im, Complex.ofReal_re, mul_zero, mul_one, sub_zero, zero_sub,
    show -β - -z.im = -(β-z.im) by ring]
  exact add_le_add (weight_bound hz ω)
    (weight_bound (show β - z.im ∈ Set.Icc 0 β from
      ⟨sub_nonneg.mpr hz.2, sub_le_self _ hz.1⟩) ω)

theorem kmsMode_re (β ω t u : ℝ) :
    (kmsMode β ω (t + u * Complex.I)).re =
      (Real.exp (-u*ω) + Real.exp (-(β-u)*ω)) / (1 + Real.exp (-β*ω)) * Real.cos (t*ω) := by
  rw [kmsMode, Complex.div_ofReal_re, Complex.add_re, Complex.exp_re, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_zero, mul_one, add_zero, zero_add,
    sub_zero, zero_sub, neg_zero, neg_mul, Real.cos_neg, show -β - -u = -(β-u) by ring]
  ring

theorem kmsMode_lower (β ω t : ℝ) : (kmsMode β ω t).re = Real.cos (t*ω) := by
  simpa only [Complex.ofReal_zero, zero_mul, add_zero, neg_zero, sub_zero, Real.exp_zero,
    div_self (show (1 + Real.exp (-β*ω)) ≠ 0 by positivity), one_mul] using kmsMode_re β ω t 0

theorem kmsMode_upper (β ω t : ℝ) :
    (kmsMode β ω (t + β * Complex.I)).re = Real.cos (t*ω) := by
  rw [kmsMode_re, sub_self, neg_zero, zero_mul, Real.exp_zero, add_comm,
    div_self (by positivity), one_mul]

theorem kmsMode_average {β : ℝ} (hβ : 0 < β) (ω t : ℝ) :
    β⁻¹ * (∫ u in (0:ℝ)..β, (kmsMode β ω (t + u * Complex.I)).re) =
      gBeta β ω * Real.cos (t*ω) := by
  have h₁ : IntervalIntegrable (fun u => Real.exp (-u*ω)) volume 0 β :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun u => Real.exp (-(β-u)*ω)) volume 0 β :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  have he := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := β)
    (fun u : ℝ => Real.exp (-u*ω)) β
  rw [sub_self, sub_zero] at he
  simp_rw [kmsMode_re]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div,
    intervalIntegral.integral_add h₁ h₂, he]
  have hw := duhamelMultiplier_factor hβ.ne' ω
  rw [duhamelMultiplier, ite_eq_right hβ.ne'] at hw
  have hp : 0 < 1 + Real.exp (-β*ω) := by positivity
  rw [← mul_assoc, ← mul_div_assoc]
  congr 1
  rw [div_eq_iff hp.ne', mul_add, hw]
  ring


theorem kmsMode_integral_re (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ)
    (z : ℂ) (hz : z ∈ closedStrip β) :
    (∫ ω, kmsMode β ω z ∂ν).re = ∫ ω, (kmsMode β ω z).re ∂ν := by
  have hc : Continuous (fun ω => kmsMode β ω z) :=
    (kmsMode_continuous β).comp (continuous_id.prodMk (continuous_const (y := z)))
  have hi : Integrable (fun ω => kmsMode β ω z) ν :=
    (integrable_const 2).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun ω => kmsMode_bound β ω z hz)
  exact (integral_re hi).symm

namespace KMSStrip
variable {β : ℝ} {lo hi : ℝ → ℂ} {f : ℂ → ℂ} {ν : Measure ℝ} [IsFiniteMeasure ν]

/-- The full real part of the strip is fixed by the symmetric spectrum. -/
theorem spectral_re (hf : KMSStrip β lo hi f) (hβ : 0 < β)
    (hl : ∀ t, (lo t).re = cosineCorrelation ν t)
    (hu : ∀ t, (hi t).re = cosineCorrelation ν t)
    {z : ℂ} (hz : z ∈ closedStrip β) :
    (f z).re = ∫ ω, (kmsMode β ω z).re ∂ν := by
  rw [← kmsMode_integral_re ν β z hz]
  refine hf.re_eq (kmsStrip_integral ν (kmsMode_continuous β) (kmsMode_differentiable β)
    (kmsMode_bound β)) hβ ?_ ?_ hz
  · intro t
    rw [hl, kmsMode_integral_re ν β t (by simp [closedStrip, hβ.le])]
    simp only [kmsMode_lower, cosineCorrelation]
  · intro t
    rw [hu, kmsMode_integral_re ν β _ (by simp [closedStrip, hβ.le])]
    simp only [kmsMode_upper, cosineCorrelation]

/-- Equation (mult) at all real times for an arbitrary autocorrelation
satisfying the KMS strip condition, including continuous spectra. -/
theorem duhamel_eq (hf : KMSStrip β lo hi f) (hβ : 0 < β)
    (hl : ∀ t, (lo t).re = cosineCorrelation ν t)
    (hu : ∀ t, (hi t).re = cosineCorrelation ν t) (t : ℝ) :
    β⁻¹ * (∫ u in (0:ℝ)..β, (f (t + u * Complex.I)).re) =
      cosineCorrelation (duhamelMeasure β ν) t := by
  let F (u ω : ℝ) := (kmsMode β ω (t + u * Complex.I)).re
  have hm (u : ℝ) (hu' : u ∈ Set.Icc 0 β) : (t:ℂ) + u * Complex.I ∈ closedStrip β := by
    simpa [closedStrip] using hu'
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Set.uIoc 0 β)).prod ν) := by
    have hc : Continuous (Function.uncurry F) :=
      Complex.continuous_re.comp ((kmsMode_continuous β).comp
        (show Continuous (fun p : ℝ × ℝ => (p.2, (t:ℂ) + p.1 * Complex.I)) by fun_prop))
    rw [Set.uIoc_of_le hβ.le]
    refine (integrable_const 2).mono' hc.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := β)))] with x hx
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans
      (kmsMode_bound β x.2 _ (hm x.1 ⟨hx.1.le, hx.2⟩))
  have he : (∫ u in (0:ℝ)..β, (f (t + u * Complex.I)).re) =
      ∫ u in (0:ℝ)..β, ∫ ω, F u ω ∂ν := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hβ.le]
    exact fun u hu' => hf.spectral_re hβ hl hu (hm u hu')
  rw [he, intervalIntegral_integral_swap hint, ← integral_const_mul,
    cosineCorrelation, integral_duhamelMeasure]
  exact integral_congr_ae (Eventually.of_forall fun ω => kmsMode_average hβ ω t)

end KMSStrip
end Hubbard.Line


