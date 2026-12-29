module

public import Hubbard.TraceDetStep

/-!
# First and second moments of a spectral step determinant

After rescaling the Gaussian law to unit variance, `N * (det - 1)`
has a centered leading term. Its remaining linear and constant terms
vanish as the mesh is refined. A common square-integrable majorant
also controls the squared error.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace Hubbard.TraceSystem.DetMesh
open TraceBrownian

variable (z : ℂ) (ξ : ℝ)

theorem memLp_factor (N : ℕ) : MemLp (factor z ξ N) 2 (noiseLaw N) := by
  unfold factor
  exact (((memLp_const _).add (((RealMesh.memLp_energy N).ofReal (K := ℂ)).const_mul _)).add
    (((Step.coord_memLp N 2 2 (by finiteness)).ofReal (K := ℂ)).const_mul _)).add (memLp_const _)

private def scale (N : ℕ) (y : Fin 3 → ℝ) (l : Fin 3) := Real.sqrt (N:ℝ)⁻¹ * y l

private theorem scale_law (N : ℕ) : HasLaw (scale N) (noiseLaw N) (noiseLaw 1) := by
  refine ⟨(measurable_pi_iff.mpr fun _ =>
    measurable_const.mul (measurable_pi_apply _)).aemeasurable, ?_⟩
  have he : NNReal.mk ((Real.sqrt (N:ℝ)⁻¹)^2) (sq_nonneg _) = 1 / (N : ℝ≥0) := by
    apply NNReal.eq
    simp [Real.sq_sqrt]
  unfold scale noiseLaw
  rw [Measure.pi_map_pi (f := fun _ t => Real.sqrt (N:ℝ)⁻¹ * t) (by fun_prop)]
  simp only [gaussianReal_map_const_mul,he,Nat.cast_one,div_one,mul_one,mul_zero]

private def leading (y : Fin 3 → ℝ) : ℂ := z^2 * (RealMesh.centered 1 y : ℂ)
private def linear (y : Fin 3 → ℝ) : ℂ := (z^3 * ξ / 2) * (y 2 : ℂ)
private def bias : ℂ := (3*z^2/8)^2 + z^4 * (ξ:ℂ)^2/4

private def correction (N : ℕ) (y : Fin 3 → ℝ) : ℂ :=
  leading z y + (Real.sqrt (N:ℝ)⁻¹:ℂ) * linear z ξ y + (N:ℂ)⁻¹ * bias z ξ

private theorem factor_scale (N : ℕ) (y : Fin 3 → ℝ) :
    factor z ξ N (scale N y) = 1 + (N:ℂ)⁻¹ * correction z ξ N y := by
  have he : RealMesh.energy (scale N y) = (N:ℝ)⁻¹ * RealMesh.energy y := by
    simp only [RealMesh.energy,scale,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (N:ℝ)⁻¹),
      Finset.mul_sum]
  rw [factor,he,correction,leading,linear,bias,RealMesh.centered]
  unfold scale
  push_cast
  ring

private theorem memLp_leading : MemLp (leading z) 2 (noiseLaw 1) :=
  ((RealMesh.memLp_centered 1).ofReal (K := ℂ)).const_mul _

private theorem memLp_linear : MemLp (linear z ξ) 2 (noiseLaw 1) :=
  ((Step.coord_memLp 1 2 2 (by finiteness)).ofReal (K := ℂ)).const_mul _

private theorem memLp_correction (N : ℕ) : MemLp (correction z ξ N) 2 (noiseLaw 1) :=
  ((memLp_leading z).add ((memLp_linear z ξ).const_mul _)).add (memLp_const _)

private theorem integral_leading : (∫ y, leading z y ∂noiseLaw 1) = 0 := by
  unfold leading
  rw [integral_const_mul,integral_complex_ofReal,RealMesh.integral_centered]
  simp

private def majorant (y : Fin 3 → ℝ) := ‖leading z y‖ + ‖linear z ξ y‖ + ‖bias z ξ‖

private theorem memLp_majorant : MemLp (majorant z ξ) 2 (noiseLaw 1) :=
  ((memLp_leading z).norm.add (memLp_linear z ξ).norm).add (memLp_const _)

private theorem correction_bound (N : ℕ) (y : Fin 3 → ℝ) :
    ‖correction z ξ N y‖ ≤ majorant z ξ y := by
  have hn : (N:ℝ)⁻¹ ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl|h
    · simp
    exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr h)
  have hs : Real.sqrt (N:ℝ)⁻¹ ≤ 1 := by simpa using Real.sqrt_le_sqrt hn
  rw [correction,majorant]
  refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add le_rfl ?_)) ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) hs
  · rw [norm_mul,norm_inv,Complex.norm_natCast]
    exact mul_le_of_le_one_left (norm_nonneg _) hn

private theorem inv_tendsto : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem correction_tendsto (y : Fin 3 → ℝ) :
    Tendsto (fun N => correction z ξ N y) atTop (𝓝 (leading z y)) := by
  have hs := (inv_tendsto.sqrt.ofReal.mul_const (linear z ξ y))
  have hb := (inv_tendsto.ofReal.mul_const (bias z ξ))
  simpa [correction] using (hs.const_add (leading z y)).add hb

private theorem integral_factor (N : ℕ) :
    (∫ y, factor z ξ N y ∂noiseLaw N) =
      1 + (N:ℂ)⁻¹ * (∫ y, correction z ξ N y ∂noiseLaw 1) := by
  rw [← (scale_law N).integral_comp (memLp_factor z ξ N).aestronglyMeasurable]
  simp only [Function.comp_apply,factor_scale]
  rw [integral_add (integrable_const _) (((memLp_correction z ξ N).integrable
    (by norm_num)).const_mul _),integral_const_mul]
  simp

private theorem integral_factor_error (N : ℕ) :
    (∫ y, ‖factor z ξ N y - 1‖^2 ∂noiseLaw N) =
      ((N:ℝ)⁻¹)^2 * (∫ y, ‖correction z ξ N y‖^2 ∂noiseLaw 1) := by
  have hi := ((memLp_factor z ξ N).sub (memLp_const 1)).norm.integrable_sq
  simp only [Pi.sub_apply] at hi
  rw [← (scale_law N).integral_comp hi.aestronglyMeasurable]
  simp only [Function.comp_apply,factor_scale,add_sub_cancel_left,norm_mul,
    norm_inv,Complex.norm_natCast,mul_pow,integral_const_mul]

theorem scaled_mean :
    Tendsto (fun N : ℕ => (N:ℂ) * ((∫ y, factor z ξ N y ∂noiseLaw N) - 1))
      atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := noiseLaw 1)
    (majorant z ξ) (fun N => (memLp_correction z ξ N).aestronglyMeasurable)
    ((memLp_majorant z ξ).integrable (by norm_num))
    (fun N => ae_of_all _ (correction_bound z ξ N)) (ae_of_all _ (correction_tendsto z ξ))
  rw [integral_leading] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [integral_factor,add_sub_cancel_left,mul_inv_cancel_left₀ (by exact_mod_cast hN.ne' : (N:ℂ) ≠ 0)]

private theorem scaled_error :
    Tendsto (fun N : ℕ => (N:ℝ) * (∫ y, ‖factor z ξ N y - 1‖^2 ∂noiseLaw N))
      atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := noiseLaw 1)
    (fun y => majorant z ξ y ^ 2)
    (fun N => (memLp_correction z ξ N).norm.integrable_sq.aestronglyMeasurable)
    (memLp_majorant z ξ).integrable_sq
    (fun N => ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (correction_bound z ξ N y) 2)
    (ae_of_all _ fun y => (correction_tendsto z ξ y).norm.pow 2)
  have ht := inv_tendsto.mul h
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [integral_factor_error]
  field_simp

/-- Express the mean square error using the first two scalar moments. -/
theorem integral_error {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℂ} (hf : Integrable f μ) (h₂ : Integrable (fun x => ‖f x‖^2) μ) :
    (∫ x, ‖f x - 1‖^2 ∂μ) = (∫ x, ‖f x‖^2 ∂μ) + 1 - 2 * (∫ x, f x ∂μ).re := by
  have he (x : α) : ‖f x - 1‖^2 = ‖f x‖^2 + 1 - 2 * RCLike.re (f x) := by
    rw [Complex.sq_norm,Complex.normSq_sub,Complex.sq_norm]
    simp [RCLike.re_to_complex]
  simp_rw [he]
  rw [integral_sub (h₂.fun_add (integrable_const _)) (hf.re.const_mul _),
    integral_add h₂ (integrable_const _),integral_const_mul,integral_re hf]
  simp [RCLike.re_to_complex]

theorem scaled_second :
    Tendsto (fun N : ℕ => (N:ℝ) * ((∫ y, ‖factor z ξ N y‖^2 ∂noiseLaw N) - 1))
      atTop (𝓝 0) := by
  have hr := Complex.continuous_re.continuousAt.tendsto.comp (scaled_mean z ξ)
  simp only [Function.comp_def,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,
    sub_zero,Complex.sub_re,Complex.one_re,Complex.zero_re] at hr
  have h := (scaled_error z ξ).add (hr.const_mul 2)
  rw [mul_zero,zero_add] at h
  refine h.congr fun N => ?_
  have hm := memLp_factor z ξ N
  rw [integral_error (hm.integrable (by norm_num)) hm.norm.integrable_sq]
  ring

end Hubbard.TraceSystem.DetMesh
