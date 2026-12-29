module

public import Hubbard.TraceUnitaryStep
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The two moments of the real Euler norm factor

Under Gaussian rescaling the one-step scalar has the form
`1 + bias / N² + centered / N`, where `centered` has mean zero and
finite second moment under the fixed unit law. Independence raises
the first two moments to the power `N`.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace Hubbard.TraceSystem.RealMesh
open TraceBrownian

theorem memLp_energy (N : ℕ) : MemLp energy 2 (noiseLaw N) := by
  unfold energy
  refine memLp_finsetSum _ fun a _ => ?_
  apply (memLp_two_iff_integrable_sq
    ((measurable_pi_apply a).pow_const 2).aestronglyMeasurable).mpr
  have h := (Step.coord_memLp N a (↑(4:ℕ)) (by finiteness)).integrable_norm_pow'
  simp only [← pow_mul]
  simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using h

theorem integral_energy : (∫ y, energy y ∂noiseLaw 1) = 3 := by
  have h (a : Fin 3) : (∫ y, y a ^ 2 ∂noiseLaw 1) = 1 := by
    have hl : HasLaw (fun y : Fin 3 → ℝ => y a) (gaussianReal 0 1) (noiseLaw 1) := by
      simpa using Step.coord_law 1 a
    refine (hl.integral_comp (f := fun z : ℝ => z^2) (by fun_prop)).trans ?_
    simpa [Line.Gaussian.standardMoment, Line.Gaussian.pairing] using
      Line.Gaussian.standardMoment_even 1
  unfold energy
  rw [integral_finsetSum _ fun a _ => (Step.coord_memLp 1 a 2 (by finiteness)).integrable_sq]
  simp [h]

def centered (x : ℝ) (y : Fin 3 → ℝ) : ℝ := x^2/4 * (energy y - 3)

def bias (x : ℝ) : ℝ := (3*x^2/8)^2

def stepMean (x : ℝ) (N : ℕ) : ℝ := 1 + ((N:ℝ)⁻¹)^2 * bias x

def second (x : ℝ) : ℝ := ∫ y, centered x y ^ 2 ∂noiseLaw 1

theorem memLp_centered (x : ℝ) : MemLp (centered x) 2 (noiseLaw 1) :=
  ((memLp_energy 1).sub (memLp_const 3)).const_mul _

theorem integral_centered (x : ℝ) : (∫ y, centered x y ∂noiseLaw 1) = 0 := by
  unfold centered
  rw [integral_const_mul, integral_sub ((memLp_energy 1).integrable (by norm_num))
    (integrable_const _), integral_energy]
  simp

theorem memLp_factor (x : ℝ) (N : ℕ) : MemLp (factor x N) 2 (noiseLaw N) :=
  (memLp_const _).add ((memLp_energy N).const_mul _)

private def scale (N : ℕ) (y : Fin 3 → ℝ) (a : Fin 3) := Real.sqrt (N:ℝ)⁻¹ * y a

private theorem scale_law (N : ℕ) : HasLaw (scale N) (noiseLaw N) (noiseLaw 1) := by
  refine ⟨(measurable_pi_iff.mpr fun a =>
    measurable_const.mul (measurable_pi_apply a)).aemeasurable, ?_⟩
  have he : NNReal.mk ((Real.sqrt (N:ℝ)⁻¹)^2) (sq_nonneg _) = 1 / (N:ℝ≥0) := by
    apply NNReal.eq
    simp [Real.sq_sqrt]
  unfold scale noiseLaw
  rw [Measure.pi_map_pi (f := fun _ z => Real.sqrt (N:ℝ)⁻¹ * z) (by fun_prop)]
  simp only [gaussianReal_map_const_mul, he, Nat.cast_one, div_one, mul_one, mul_zero]

private theorem factor_scale (x : ℝ) (N : ℕ) (y : Fin 3 → ℝ) :
    factor x N (scale N y) = stepMean x N + (N:ℝ)⁻¹ * centered x y := by
  have he : energy (scale N y) = (N:ℝ)⁻¹ * energy y := by
    simp only [energy, scale, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ)⁻¹), Finset.mul_sum]
  rw [factor, he, stepMean, bias, centered]
  ring

theorem integral_factor (x : ℝ) (N : ℕ) :
    (∫ y, factor x N y ∂noiseLaw N) = stepMean x N := by
  rw [← (scale_law N).integral_comp (memLp_factor x N).aestronglyMeasurable]
  simp only [Function.comp_apply, factor_scale]
  rw [integral_add (integrable_const _) (((memLp_centered x).integrable (by norm_num)).const_mul _),
    integral_const_mul, integral_centered]
  simp

theorem integral_factor_sq (x : ℝ) (N : ℕ) :
    (∫ y, factor x N y ^ 2 ∂noiseLaw N) = (stepMean x N)^2 + ((N:ℝ)⁻¹)^2 * second x := by
  have h := memLp_centered x
  have he (y : Fin 3 → ℝ) : factor x N (scale N y)^2 =
      ((stepMean x N)^2 + (2 * stepMean x N * (N:ℝ)⁻¹) * centered x y) +
        ((N:ℝ)⁻¹)^2 * centered x y ^ 2 := by rw [factor_scale]; ring
  rw [← (scale_law N).integral_comp (memLp_factor x N).integrable_sq.aestronglyMeasurable]
  simp only [Function.comp_apply, he]
  have h₁ := (h.integrable (by norm_num)).const_mul (2 * stepMean x N * (N:ℝ)⁻¹)
  rw [integral_add ((integrable_const _).fun_add h₁) (h.integrable_sq.const_mul _),
    integral_add (integrable_const _) h₁, integral_const_mul, integral_centered, integral_const_mul]
  simp [second]

private theorem prod_integral (N : ℕ) (f : (Fin 3 → ℝ) → ℝ) (hf : Integrable f (noiseLaw N)) :
    Integrable (fun ω => ∏ i, f (inc N i ω)) prob ∧
    (∫ ω, ∏ i, f (inc N i ω) ∂prob) = (∫ y, f y ∂noiseLaw N)^N := by
  have hi := Integrable.fintype_prod (μ := fun _ : Fin N => noiseLaw N)
    (f := fun _ => f) (fun _ => hf)
  refine ⟨(inc_joint_law N).integrable_comp hi,
    ((inc_joint_law N).integral_comp hi.aestronglyMeasurable).trans ?_⟩
  rw [integral_fintype_prod_eq_pow, Fintype.card_fin]

theorem total_moments (x : ℝ) (N : ℕ) :
    Integrable (total x N) prob ∧ (∫ ω, total x N ω ∂prob) = stepMean x N ^ N ∧
    Integrable (fun ω => total x N ω ^ 2) prob ∧
    (∫ ω, total x N ω ^ 2 ∂prob) = ((stepMean x N)^2 + ((N:ℝ)⁻¹)^2 * second x)^N := by
  have h := memLp_factor x N
  have h₁ := prod_integral N _ (h.integrable (by norm_num))
  have h₂ := prod_integral N _ h.integrable_sq
  rw [integral_factor] at h₁
  rw [integral_factor_sq] at h₂
  simp only [total, ← Finset.prod_pow] at h₂ ⊢
  exact ⟨h₁.1, h₁.2, h₂⟩

private theorem pow_limit (g : ℝ → ℝ) (hg : Continuous g) :
    Tendsto (fun N : ℕ => (1 + ((N:ℝ)⁻¹)^2 * g (N:ℝ)⁻¹)^N) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h : Tendsto (fun n : ℕ => (n:ℝ) * (((n:ℝ)⁻¹)^2 * g (n:ℝ)⁻¹)) atTop (𝓝 0) := by
    have h' := ht.mul ((hg.tendsto 0).comp ht)
    rw [zero_mul] at h'
    refine h'.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    simp only [Function.comp_apply]
    field_simp
  simpa only [Real.exp_zero] using Real.tendsto_one_add_pow_exp_of_tendsto
    (g := fun n => ((n:ℝ)⁻¹)^2 * g (n:ℝ)⁻¹) h

theorem tendsto_total_sq_error (x : ℝ) :
    Tendsto (fun N : ℕ => ∫ ω, (total x N ω - 1)^2 ∂prob) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun N => stepMean x N ^ N) atTop (𝓝 1) :=
    pow_limit (fun _ => bias x) continuous_const
  have h₂ : Tendsto (fun N : ℕ => ((stepMean x N)^2 + ((N:ℝ)⁻¹)^2 * second x)^N)
      atTop (𝓝 1) := by
    refine (pow_limit (fun t => 2*bias x + t^2 * (bias x)^2 + second x) (by fun_prop)).congr ?_
    intro N
    unfold stepMean
    ring
  have h := (h₂.sub (h₁.const_mul 2)).add_const 1
  norm_num at h
  refine h.congr fun N => ?_
  obtain ⟨hi, he, hi₂, he₂⟩ := total_moments x N
  simp only [sub_sq, mul_one, one_pow]
  rw [integral_add (hi₂.sub' (hi.const_mul 2)) (integrable_const _),
    integral_sub hi₂ (hi.const_mul 2), integral_const_mul, he, he₂]
  simp

end Hubbard.TraceSystem.RealMesh
