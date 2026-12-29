module

public import Hubbard.TraceQuadratic

/-! # Logarithms of positive second-order expansions -/

@[expose] public section
noncomputable section
open MeasureTheory Real
namespace Hubbard

private theorem log_cubic {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |log y - (log x + (y-x)*x⁻¹ - (1/2)*((y-x)*x⁻¹)^2)| ≤
      |y-x|^3 * (x⁻¹^2 * (x⁻¹+y⁻¹)) := by
  let f := fun t => log t - (log x + (t-x)*x⁻¹ - (1/2)*((t-x)*x⁻¹)^2)
  let f' := fun t => (t-x)^2 * (x⁻¹^2*t⁻¹)
  have ht (t) (h : t ∈ Set.uIcc x y) : 0 < t := (lt_min hx hy).trans_le h.1
  have hd (t) (h : t ∈ Set.uIcc x y) : HasDerivAt f (f' t) t := by
    have hg := ((hasDerivAt_id' t).sub_const x).mul_const x⁻¹
    refine ((hasDerivAt_log (ht t h).ne').sub
      ((hg.const_add (log x)).sub ((hg.pow 2).const_mul (1/2)))).congr_deriv ?_
    have := ht t h
    unfold f'
    norm_num
    field_simp
    ring
  have hb (t) (h : t ∈ Set.uIcc x y) :
      ‖f' t‖ ≤ |y-x|^2 * (x⁻¹^2 * (x⁻¹+y⁻¹)) := by
    have hp := ht t h
    have hi : t⁻¹ ≤ x⁻¹ + y⁻¹ := by
      rcases le_total x y with hxy|hyx
      · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
        exact inv_anti₀ hx (by simpa [min_eq_left hxy] using h.1)
      · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
        exact inv_anti₀ hy (by simpa [min_eq_right hyx] using h.1)
    unfold f'
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (by positivity : 0 < x⁻¹^2*t⁻¹)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (Set.abs_sub_left_of_mem_uIcc h) _)
      (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by positivity) (by positivity)
  have he := (convex_uIcc (𝕜 := ℝ) x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t h => (hd t h).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  rw [show f x = 0 by simp [f],sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at he
  exact he.trans_eq (by ring)

variable {α J : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {a : J → ℝ} {F x l q : J → α → ℝ}

omit [IsProbabilityMeasure μ] in
theorem AllMoments.log (h : AllMoments μ x) (hi : AllMoments μ (fun i w => (x i w)⁻¹))
    (hx : ∀ i, ∀ᵐ w ∂μ, 0 < x i w) : AllMoments μ (fun i w => Real.log (x i w)) := by
  refine (h.add hi).mono (fun i => (h.meas i).aemeasurable.log.aestronglyMeasurable) fun i => ?_
  filter_upwards [hx i] with w hp
  have hh := log_le_sub_one_of_pos hp
  have hh' := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hh'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < x i w + (x i w)⁻¹)]
  exact abs_le.mpr ⟨by linarith,by linarith [inv_pos.mpr hp]⟩

theorem Quadratic.log (h : Quadratic μ a F x l q) (ha : ∀ i, |a i| ≤ 1)
    (hne : ∀ i, a i ≠ 0)
    (hx : ∀ i, ∀ᵐ w ∂μ, 0 < x i w) (hF : ∀ i, ∀ᵐ w ∂μ, 0 < F i w)
    (hi : AllMoments μ (fun i w => (x i w)⁻¹))
    (hj : AllMoments μ (fun i w => (F i w)⁻¹)) :
    Quadratic μ a (fun i w => Real.log (F i w)) (fun i w => Real.log (x i w))
      (fun i w => l i w * (x i w)⁻¹)
      (fun i w => q i w * (x i w)⁻¹ - (1/2)*(l i w * (x i w)⁻¹)^2) := by
  have h₀ := h.1.log hi hx
  have h₃ := (h.moments ha).log hj hF
  let Z := fun i w => (F i w-x i w)*(x i w)⁻¹
  have hz := (h.sub (fixed h.1)).mul (fixed hi) ha
  simp only [sub_self,sub_zero,zero_mul,mul_zero,add_zero] at hz
  have hg := ((fixed h₀).add hz).sub ((hz.mul hz ha).const_mul (1/2))
  simp only [zero_mul,mul_zero,add_zero,zero_add,sub_zero,← sq,zero_pow (by decide : 2 ≠ 0)] at hg
  let P := fun i w => Real.log (x i w) + Z i w - (1/2)*(Z i w)^2
  let S := fun i w => (Real.log (F i w) - P i w) / a i ^ 3
  have hs : AllMoments μ S := by
    obtain ⟨_,hl,hq,R,hR,he⟩ := h
    have hp := hg.moments ha
    have A := step (μ := μ) ha
    have hd := (hl.add ((A.mul hq).add ((A.pow 2).mul hR))).norm
    refine ((hd.pow 3).mul ((hi.pow 2).mul (hi.add hj))).mono
      (fun i => (((h₃.meas i).sub (hp.meas i)).aemeasurable.div_const (a i^3)).aestronglyMeasurable)
      fun i => ?_
    filter_upwards [hx i,hF i,he i] with w hw hw' he
    have hh := log_cubic hw hw'
    have hh' : F i w - x i w = a i * (l i w + (a i*q i w + a i^2*R i w)) := by rw [he]; ring
    change ‖(Real.log (F i w) - P i w) / a i^3‖ ≤ _
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos (norm_pos_iff.mpr (hne i)) _)]
    refine (show ‖Real.log (F i w) - P i w‖ ≤ _ from hh).trans ?_
    rw [hh',abs_mul,mul_pow,Real.norm_eq_abs (a i)]
    rw [mul_assoc, mul_comm _ (|a i|^3),Real.norm_eq_abs,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
  obtain ⟨h₀',h₁',h₂',R,hR,he⟩ := hg
  refine ⟨h₀',h₁',h₂',_,hR.add hs,fun i => ?_⟩
  filter_upwards [he i] with w hw
  change P i w = _ at hw
  unfold S
  rw [mul_add (a i ^ 3),← add_assoc,← hw,mul_div_cancel₀ _ (pow_ne_zero _ (hne i)),add_sub_cancel]

end Hubbard
