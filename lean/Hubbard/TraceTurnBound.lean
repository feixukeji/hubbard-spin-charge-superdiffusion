module

public import Hubbard.TraceLogPlane

/-!
# Deterministic error in the angular derivative

The regularized coefficient times its argument differs from one by
`1 / (1 + ‖z‖²)` in norm. For a small projection this is absorbed by
the negative projection moment. For larger projections the lower bound
on the product of the scale and the defect controls the same error.
-/

@[expose] public section
noncomputable section
namespace Hubbard.TraceRank
open TraceLog

private lemma projection_power {p : ℝ} (hp : 0 < p) :
    Real.sqrt p * (p^2)^(-(3/4 : ℝ)) = p⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hp.le, ← Real.rpow_add hp,
    show (1:ℝ)/2 + ((2:ℕ) : ℝ) * (-(3/4 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]

/-- Separate a fourth moment from the negative moment of a projection. -/
lemma proj_young {H p : ℝ} (hH : 0 ≤ H) (hp : 0 < p) :
    H*p⁻¹ ≤ 1 + H^4 + (p^2)^(-(3/4 : ℝ)) := by
  rcases le_total (H * Real.sqrt p) 1 with h | h
  · rw [← projection_power hp, ← mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) h).trans (le_add_of_nonneg_left (by positivity))
  · have hi : p⁻¹ ≤ H^2 := by
      rw [inv_le_iff_one_le_mul₀ hp]
      have hs := one_le_pow₀ h (n := 2)
      rwa [mul_pow, Real.sq_sqrt hp.le] at hs
    have hc : H^3 ≤ 1 + H^4 := by
      rcases le_total H 1 with h₁ | h₁
      · exact (pow_le_one₀ hH h₁).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ h₁ (by decide : 3 ≤ 4)).trans (le_add_of_nonneg_left zero_le_one)
    refine (mul_le_mul_of_nonneg_left hi hH).trans ?_
    rw [← pow_succ']
    exact hc.trans (le_add_of_nonneg_right (by positivity))

private lemma coeff_residual (z : ℂ) : ‖velCoeff z * z - 1‖ = (argument z)⁻¹ := by
  have ha : (argument z : ℂ) = 1 + z * star z := by
    rw [argument, Complex.ofReal_add, Complex.ofReal_one, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have he : star z * z - (argument z : ℂ) = -1 := by rw [ha]; ring
  rw [velCoeff, div_mul_eq_mul_div, div_sub_one (Complex.ofReal_ne_zero.mpr (argument_pos z).ne'),
    he, norm_div, norm_neg, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (argument_pos z), one_div]

private lemma vel_ratio_error {z v A B : ℂ} {R p δ : ℝ} (hR : 0 < R) (hp : 0 < p)
    (hA : ‖A‖ = R*p) (hB : ‖B‖ ≤ R) (hz : ‖z-A‖ ≤ δ) (hv : ‖v-B‖ ≤ δ) :
    |vel z v - (B/A).re| ≤ δ + (δ + (argument z)⁻¹)*p⁻¹ := by
  have ha : A ≠ 0 := norm_pos_iff.mp (hA.symm ▸ mul_pos hR hp : 0 < ‖A‖)
  have hb : ‖B/A‖ ≤ p⁻¹ := by
    rw [norm_div, hA, div_le_iff₀ (mul_pos hR hp), mul_left_comm, inv_mul_cancel₀ hp.ne', mul_one]
    exact hB
  have hc : ‖velCoeff z * A - 1‖ ≤ δ + (argument z)⁻¹ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (velCoeff z * z) _).trans ?_
    rw [← mul_sub, coeff_residual]
    exact add_le_add ((norm_mul_le_of_le (norm_velCoeff_le z)
      (show ‖A-z‖ ≤ δ by rwa [norm_sub_rev])).trans_eq (one_mul _)) le_rfl
  have he : velCoeff z * v - B/A =
      velCoeff z * (v-B) + (velCoeff z * A - 1) * (B/A) := by
    rw [sub_mul, one_mul, mul_assoc, mul_div_cancel₀ _ ha, mul_sub, sub_add_sub_cancel]
  rw [vel_eq_re, ← Complex.sub_re, he]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le ..).trans ?_)
  exact add_le_add ((norm_mul_le_of_le (norm_velCoeff_le z) hv).trans_eq (one_mul _))
    (norm_mul_le_of_le hc hb)

private lemma projection_residual {z A : ℂ} {R p δ : ℝ}
    (hp1 : p ≤ 1) (hd : 0 ≤ δ) (hD : 1 ≤ R*δ) (hA : ‖A‖ = R*p)
    (hz : ‖z-A‖ ≤ δ) (hp : 0 < p) :
    p ≤ 2 * δ * argument z := by
  rcases le_total 1 δ with h | h
  · exact hp1.trans (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_argument z))
  have ha : ‖A‖ ≤ 2 * argument z := by
    have he := norm_le_norm_sub_add A z
    rw [norm_sub_rev] at he
    unfold argument
    nlinarith [sq_nonneg (‖z‖ - 1)]
  rw [hA] at ha
  linarith only [mul_le_mul_of_nonneg_right hD hp.le, mul_le_mul_of_nonneg_left ha hd]

/-- Compare the regularized angular derivative with the leading ratio
when both complex inputs are known up to the same absolute defect. -/
theorem turn_error {z v A B : ℂ} {R p δ ε : ℝ}
    (hR : 0 < R) (hp : 0 < p) (hp1 : p ≤ 1) (hd : 0 ≤ δ) (hD : 1 ≤ R*δ)
    (he : 0 < ε) (he1 : ε ≤ 1) (hA : ‖A‖ = R*p) (hB : ‖B‖ ≤ R)
    (hz : ‖z-A‖ ≤ δ) (hv : ‖v-B‖ ≤ δ) :
    |TraceLog.vel z v - (B/A).re| ≤
      100 * (ε*(p^2)^(-(3/4 : ℝ)) + (ε^4)⁻¹ * δ * p⁻¹) := by
  have hu : δ ≤ δ * p⁻¹ := le_mul_of_one_le_right hd ((one_le_inv₀ hp).mpr hp1)
  have hw : δ * p⁻¹ ≤ (ε^4)⁻¹ * δ * p⁻¹ :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hd
      ((one_le_inv₀ (pow_pos he 4)).mpr (pow_le_one₀ he.le he1))) (inv_pos.mpr hp).le
  have hx : 0 ≤ ε*(p^2)^(-(3/4 : ℝ)) := by positivity
  have hy : 0 ≤ (ε^4)⁻¹ * δ * p⁻¹ := by positivity
  refine (vel_ratio_error hR hp hA hB hz hv).trans ?_
  rcases le_total p (ε^2) with h | h
  · have hs : (argument z)⁻¹ * p⁻¹ ≤ ε*(p^2)^(-(3/4 : ℝ)) := by
      refine (mul_le_of_le_one_left (inv_pos.mpr hp).le
        (inv_le_one_of_one_le₀ (one_le_argument z))).trans ?_
      rw [← projection_power hp]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨he.le, h⟩) (by positivity)
    linarith only [hs, hu, hw, hx, hy]
  · have h₄ : ε^4 ≤ p := (pow_le_pow_of_le_one he.le he1 (by decide : 2 ≤ 4)).trans h
    have hs : (argument z)⁻¹ ≤ (ε^4)⁻¹ * (2*δ) := by
      rw [inv_le_iff_one_le_mul₀ (argument_pos z), mul_assoc, inv_mul_eq_div,
        one_le_div (pow_pos he 4)]
      exact h₄.trans (projection_residual hp1 hd hD hA hz hp)
    linarith only [hu, hw, hx, hy, mul_le_mul_of_nonneg_right hs (inv_pos.mpr hp).le]

end Hubbard.TraceRank
