module

public import Hubbard.SphereAngleIntegralPower

/-!
# Integrability of the angular logarithm and tangent quotient

The eighth power of the logarithm and the `3/2` power of the quotient
are both bounded by a constant times the same negative power of the gap.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Hubbard.Sphere

def angleLogCost : ℝ := (((32/3:ℝ)^8) * anglePowerCost) ^ ((8:ℝ)⁻¹)

def angleRatioCost : ℝ := ((2:ℝ)^(3/2:ℝ) * anglePowerCost) ^ ((3/2:ℝ)⁻¹)

namespace Angle

theorem log_pow_le {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    ‖Real.log y‖ ^ (8:ℝ) ≤ (32/3:ℝ)^8 * y ^ (-(3/4:ℝ)) := by
  have h : ‖Real.log y‖ ≤ (32/3:ℝ) * y ^ (-(3/32:ℝ)) := by
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hy.le hy')]
    linarith [Real.neg_rpow_div_le_log hy.le (by norm_num : (0:ℝ) < 3/32)]
  rw [Real.rpow_ofNat]
  refine (pow_le_pow_left₀ (norm_nonneg _) h 8).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hy.le]
  norm_num

theorem ratio_pow_le {v y : ℝ} (hy : 0 < y) (hv : |v| ≤ 2 * Real.sqrt y) :
    ‖v / y‖ ^ (3/2:ℝ) ≤ (2:ℝ)^(3/2:ℝ) * y ^ (-(3/4:ℝ)) := by
  have h : ‖v / y‖ ≤ 2 * y ^ (-(1/2:ℝ)) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hy]
    refine (div_le_div_of_nonneg_right hv hy.le).trans_eq ?_
    rw [Real.sqrt_eq_rpow, mul_div_assoc,
      show -(1/2:ℝ) = 1/2 - 1 by norm_num, Real.rpow_sub hy, Real.rpow_one]
  refine (Real.rpow_le_rpow (norm_nonneg _) h (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hy.le,
    show -(1/2:ℝ) * (3/2) = -(3/4) by norm_num]

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem lp_of_gap_bound {f U : α → ℝ} {p : ℝ≥0∞} {c : ℝ}
    (hp : p ≠ 0) (hpt : p ≠ ∞) (hc : 0 ≤ c) (hf : Measurable f)
    (hi : MemLp (fun x => (1-U x) ^ (-(3/4:ℝ))) 1 μ)
    (he : (∫ x, (1-U x) ^ (-(3/4:ℝ)) ∂μ) ≤ anglePowerCost)
    (hb : ∀ᵐ x ∂μ, ‖f x‖ ^ p.toReal ≤ c * (1-U x) ^ (-(3/4:ℝ))) :
    MemLp f p μ ∧ lpNorm f p μ ≤ (c * anglePowerCost) ^ p.toReal⁻¹ := by
  have hg := (memLp_one_iff_integrable.mp hi).const_mul c
  have hm : Integrable (fun x => ‖f x‖ ^ p.toReal) μ := by
    refine hg.mono' (hf.norm.pow_const _).aestronglyMeasurable ?_
    filter_upwards [hb] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hx
  refine ⟨(integrable_norm_rpow_iff hf.aestronglyMeasurable hp hpt).mp hm, ?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal hp hpt hf.aestronglyMeasurable]
  refine Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
    ((integral_mono_ae hm hg hb).trans ?_) (by positivity)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he hc

end Angle

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {t : ℝ} {U T : α → ℝ}

theorem angle_log_lp (ht : 1 ≤ t) (hU : Measurable U)
    (hu : ∀ᵐ x ∂μ, 0 ≤ U x ∧ U x ≤ 1) (hm : ProjectionMoments μ t U) :
    MemLp (fun x => Real.log (1-U x)) 8 μ ∧
      lpNorm (fun x => Real.log (1-U x)) 8 μ ≤ angleLogCost := by
  obtain ⟨hlt, hi, he⟩ := angle_power_bound ht hU hu hm
  have h : ∀ᵐ x ∂μ, ‖Real.log (1-U x)‖ ^ (8:ℝ≥0∞).toReal ≤
      (32/3:ℝ)^8 * (1-U x) ^ (-(3/4:ℝ)) := by
    filter_upwards [hu, hlt] with x hx hx'
    rw [ENNReal.toReal_ofNat]
    exact Angle.log_pow_le (sub_pos.mpr hx') (sub_le_self _ hx.1)
  simpa only [angleLogCost, ENNReal.toReal_ofNat, Pi.sub_apply] using
    Angle.lp_of_gap_bound (p := 8) (by norm_num) (by finiteness) (by positivity : 0 ≤ (32/3:ℝ)^8)
      (measurable_const.sub hU).log hi he h

/-- The tangent moment identities are not needed for the norm bound. -/
theorem angle_ratio_lp (ht : 1 ≤ t) (hU : Measurable U)
    (hu : ∀ᵐ x ∂μ, 0 ≤ U x ∧ U x ≤ 1) (hm : ProjectionMoments μ t U)
    (hT : Measurable T) (hb : ∀ᵐ x ∂μ, |T x| ≤ 2 * Real.sqrt (1-U x)) :
    MemLp (fun x => T x / (1-U x)) (ENNReal.ofReal (3/2)) μ ∧
      lpNorm (fun x => T x / (1-U x)) (ENNReal.ofReal (3/2)) μ ≤ angleRatioCost := by
  obtain ⟨hlt, hi, he⟩ := angle_power_bound ht hU hu hm
  have hp : 0 < (3/2:ℝ) := by norm_num
  have h : ∀ᵐ x ∂μ, ‖T x / (1-U x)‖ ^ (ENNReal.ofReal (3/2)).toReal ≤
      (2:ℝ)^(3/2:ℝ) * (1-U x) ^ (-(3/4:ℝ)) := by
    filter_upwards [hb, hlt] with x hx hx'
    rw [ENNReal.toReal_ofReal hp.le]
    exact Angle.ratio_pow_le (sub_pos.mpr hx') hx
  simpa only [angleRatioCost, ENNReal.toReal_ofReal hp.le] using!
    Angle.lp_of_gap_bound (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      (by positivity : 0 ≤ (2:ℝ)^(3/2:ℝ)) (hT.div (measurable_const.sub hU)) hi he h

end Hubbard.Sphere
