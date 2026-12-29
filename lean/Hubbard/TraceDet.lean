module

public import Hubbard.TraceSpectral
public import Hubbard.TraceDetMoments
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The spectral solution has determinant one

Independence raises both one-step moments to the mesh size. They both
converge to one, so the determinant converges to one in mean square.
On the dyadic meshes the entrywise limit identifies this determinant
with that of the given solution `G`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica

namespace DetMesh

private theorem prod_integral {𝕜 : Type} [RCLike 𝕜] (N : ℕ) (f : (Fin 3 → ℝ) → 𝕜)
    (hf : Integrable f (noiseLaw N)) :
    Integrable (fun ω => ∏ i, f (inc N i ω)) prob ∧
      (∫ ω, ∏ i, f (inc N i ω) ∂prob) = (∫ y, f y ∂noiseLaw N)^N := by
  have hi := Integrable.fintype_prod (μ := fun _ : Fin N => noiseLaw N)
    (f := fun _ => f) (fun _ => hf)
  refine ⟨(inc_joint_law N).integrable_comp hi,
    ((inc_joint_law N).integral_comp hi.aestronglyMeasurable).trans ?_⟩
  rw [integral_fintype_prod_eq_pow,Fintype.card_fin]

variable (z : ℂ) (ξ : ℝ)

theorem mesh_moments (N : ℕ) :
    Integrable (fun ω => (mesh N z ξ ω).det) prob ∧
    (∫ ω, (mesh N z ξ ω).det ∂prob) = (∫ y, factor z ξ N y ∂noiseLaw N)^N ∧
    Integrable (fun ω => ‖(mesh N z ξ ω).det‖^2) prob ∧
    (∫ ω, ‖(mesh N z ξ ω).det‖^2 ∂prob) = (∫ y, ‖factor z ξ N y‖^2 ∂noiseLaw N)^N := by
  have h := memLp_factor z ξ N
  have h₁ := prod_integral N _ (h.integrable (by norm_num))
  have h₂ := prod_integral N _ h.norm.integrable_sq
  simp only [det_mesh,Complex.norm_prod,← Finset.prod_pow]
  exact ⟨h₁.1,h₁.2,h₂⟩

theorem tendsto_det_error :
    Tendsto (fun N : ℕ => ∫ ω, ‖(mesh N z ξ ω).det - 1‖^2 ∂prob) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun N : ℕ => (∫ y, factor z ξ N y ∂noiseLaw N)^N) atTop (𝓝 1) := by
    have h := Complex.tendsto_one_add_pow_exp_of_tendsto
      (g := fun N => (∫ y, factor z ξ N y ∂noiseLaw N) - 1) (scaled_mean z ξ)
    rw [Complex.exp_zero] at h
    exact h.congr fun _ => by rw [add_comm,sub_add_cancel]
  have h₂ : Tendsto (fun N : ℕ => (∫ y, ‖factor z ξ N y‖^2 ∂noiseLaw N)^N) atTop (𝓝 1) := by
    have h := Real.tendsto_one_add_pow_exp_of_tendsto
      (g := fun N => (∫ y, ‖factor z ξ N y‖^2 ∂noiseLaw N) - 1) (scaled_second z ξ)
    rw [Real.exp_zero] at h
    exact h.congr fun _ => by rw [add_comm,sub_add_cancel]
  have h := (h₂.add_const 1).sub ((Complex.continuous_re.continuousAt.tendsto.comp h₁).const_mul 2)
  norm_num only [Complex.one_re,one_add_one_eq_two,mul_one,sub_self] at h
  refine h.congr fun N => ?_
  obtain ⟨hi,he,hi₂,he₂⟩ := mesh_moments z ξ N
  rw [integral_error hi hi₂,he,he₂]
  rfl

theorem tendsto_det_inMeasure :
    TendstoInMeasure prob (fun (N : ℕ) ω => (mesh N z ξ ω).det) atTop (fun _ => 1) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
  have he (N : ℕ) : eLpNorm ((fun ω => (mesh N z ξ ω).det) - fun _ => (1:ℂ)) 2 prob =
      ENNReal.ofReal (Real.sqrt (∫ ω, ‖(mesh N z ξ ω).det - 1‖^2 ∂prob)) := by
    obtain ⟨hi,_,hi₂,_⟩ := mesh_moments z ξ N
    have hm := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mpr hi₂
    rw [(hm.sub (memLp_const 1)).eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness)]
    simp only [Pi.sub_apply,ENNReal.toReal_ofNat,Real.rpow_two,Real.sqrt_eq_rpow,one_div]
  simp_rw [he]
  simpa using ENNReal.tendsto_ofReal (tendsto_det_error z ξ).sqrt

end DetMesh

/-- For each fixed complex spectral parameter and real drift, the
Brownian solution takes values in `SL₂(ℂ)` almost surely. -/
theorem ae_det_G (z : ℂ) (ξ : ℝ) : ∀ᵐ ω ∂TraceBrownian.prob, (G z ξ ω).det = 1 := by
  have ht : ∀ᵐ ω ∂prob, Tendsto (fun k : ℕ => (mesh (2^k) z ξ ω).det) atTop
      (𝓝 (G z ξ ω).det) := by
    filter_upwards [ae_tendsto_solution (spectralD z ξ) (spectralV z)] with ω hω
    simp only [Matrix.det_fin_two]
    exact ((hω 0 0).mul (hω 1 1)).sub ((hω 0 1).mul (hω 1 0))
  have hi (k : ℕ) := (DetMesh.mesh_moments z ξ (2^k)).1.aestronglyMeasurable
  exact tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_ae hi ht)
    ((DetMesh.tendsto_det_inMeasure z ξ).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)))

end Hubbard.TraceSystem
