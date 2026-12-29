module

public import Hubbard.LineBandFourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The forward difference and the weighted Parseval estimate
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
namespace Hubbard.Line

variable {D : Finset ℤ} {v : ℤ → ℂ} {k : ℝ}

def diffBand (D : Finset ℤ) : Finset ℤ := D ∪ D.image (fun i => i-1)

theorem bandPolynomial_diff (hv : ∀ i ∉ D, v i = 0) (k : ℝ) :
    bandPolynomial (diffBand D) (fun i => v (i+1) - v i) k =
      (phase k (-1) - 1) * bandPolynomial D v k := by
  have h₁ : (∑ i ∈ diffBand D, v (i+1) * phase k i) =
      phase k (-1) * bandPolynomial D v k := by
    have hs : D.image (fun i => i-1) ⊆ diffBand D := Finset.subset_union_right
    rw [← Finset.sum_subset hs (fun i _ hi => by
      rw [hv (i+1) (fun h => hi (Finset.mem_image.mpr ⟨_,h,by omega⟩)), zero_mul]),
      Finset.sum_image (by intro x _ y _ h; dsimp at h; omega),bandPolynomial,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_add_cancel,sub_eq_add_neg,phase_add]
    ring
  have h₂ : (∑ i ∈ diffBand D, v i * phase k i) = bandPolynomial D v k :=
    (Finset.sum_subset (show D ⊆ diffBand D from Finset.subset_union_left)
      (fun i _ hi => by rw [hv i hi,zero_mul])).symm
  unfold bandPolynomial at *
  simp_rw [sub_mul,Finset.sum_sub_distrib,h₁,h₂,one_mul]

theorem abs_le_phase_diff (hk : k ∈ Set.Ioc (-π) π) :
    |k| ≤ π/2 * ‖phase k (-1) - 1‖ := by
  have h₁ := abs_le.mpr ⟨hk.1.le,hk.2⟩
  have h₂ : |k/2| ≤ π/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right h₁ (by norm_num)
  have h := Real.mul_abs_le_abs_sin h₂
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  have he : phase k (-1) = Complex.exp (Complex.I * ((-k:ℝ):ℂ)) := by
    simp only [phase, Int.cast_neg, Int.cast_one, mul_neg,mul_one,Complex.ofReal_neg]
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,neg_div,Real.sin_neg,
    abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh := mul_le_mul_of_nonneg_left h Real.pi_pos.le
  rw [← mul_assoc, mul_div_cancel₀ _ Real.pi_pos.ne'] at hh
  linarith

theorem bandRealIntegral_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ k ∈ Set.Ioc (-π) π, f k ≤ g k) : bandRealIntegral f ≤ bandRealIntegral g :=
  div_le_div_of_nonneg_right (setIntegral_mono_on hf.integrableOn_Ioc hg.integrableOn_Ioc
    measurableSet_Ioc h) (by positivity)

theorem bandRealIntegral_const_mul (a : ℝ) (f : ℝ → ℝ) :
    bandRealIntegral (fun k => a * f k) = a * bandRealIntegral f := by
  rw [bandRealIntegral,bandRealIntegral,integral_const_mul,mul_div_assoc]

theorem bandRealIntegral_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    bandRealIntegral (fun k => f k + g k) = bandRealIntegral f + bandRealIntegral g := by
  rw [bandRealIntegral,bandRealIntegral,bandRealIntegral,integral_add hf.integrableOn_Ioc
    hg.integrableOn_Ioc,add_div]

theorem band_parseval_second (hv : ∀ i ∉ D, v i = 0) :
    bandRealIntegral (fun k => k^2 * ‖bandPolynomial D v k‖^2) ≤
      (π/2)^2 * ∑ i ∈ diffBand D, ‖v (i+1) - v i‖ ^ 2 := by
  let v' := fun i => v (i+1) - v i
  rw [← band_parseval (diffBand D) v',← bandRealIntegral_const_mul]
  refine bandRealIntegral_mono ((continuous_id.pow 2).mul
    ((continuous_bandPolynomial D v).norm.pow 2))
      (((continuous_bandPolynomial (diffBand D) v').norm.pow 2).const_mul _) ?_
  intro k hk
  unfold v'
  rw [bandPolynomial_diff hv,norm_mul,mul_pow,← mul_assoc, ← mul_pow (π/2),← sq_abs k]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg k)
    (abs_le_phase_diff hk) 2) (by positivity)

theorem band_parseval_weighted (hv : ∀ i ∉ D, v i = 0) (R : ℝ) :
    bandRealIntegral (fun k => (1+R^2*k^2) * ‖bandPolynomial D v k‖^2) ≤
      (∑ i ∈ D, ‖v i‖^2) +
        R^2 * ((π/2)^2 * ∑ i ∈ diffBand D, ‖v (i+1) - v i‖ ^ 2) := by
  have hf : Continuous (fun k => ‖bandPolynomial D v k‖ ^ 2) := (continuous_bandPolynomial D v).norm.pow 2
  have hg : Continuous (fun k => R^2 * (k^2 * ‖bandPolynomial D v k‖ ^ 2)) :=
    ((continuous_id.pow 2).mul hf).const_mul _
  simp only [add_mul,one_mul,mul_assoc]
  rw [bandRealIntegral_add hf hg,
    bandRealIntegral_const_mul,band_parseval]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (band_parseval_second hv) (sq_nonneg _))

end Hubbard.Line