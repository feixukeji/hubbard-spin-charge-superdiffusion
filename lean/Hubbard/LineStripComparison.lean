module

public import Hubbard.LineCurrentOrbit
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A mixed Duhamel estimate on the infinite chain

For self-adjoint local representatives the derivative in the second
argument is skew before multiplication by i. Both edges of its KMS strip
are bounded by the same product of zero-momentum norms. Integrating the
resulting Lipschitz estimate compares the imaginary-time average to the
ordinary symmetrised product.
-/

@[expose] public section
noncomputable section
open MeasureTheory

namespace Hubbard.Line

variable (p : Model) {X Y : Family}

theorem Local.star_delta_of_self (hy : Local Y) (hs : IsSelfAdjoint (ofQuasi hy.quasi)) :
    star (ofQuasi (hy.delta_local p).quasi) = -ofQuasi (hy.delta_local p).quasi := by
  change star (ofQuasi hy.quasi) = ofQuasi hy.quasi at hs
  have hd := hy.hasDerivAt_flow p 0
  rw [flow_zero] at hd
  have hs' := hd.star
  simp only [← map_star, hs, star_smul, Complex.star_def, Complex.conj_I, neg_smul] at hs'
  have he := hs'.unique hd
  apply (smul_right_injective _ Complex.I_ne_zero)
  simpa only [smul_neg] using neg_eq_iff_eq_neg.mp he

theorem inner_local_real (hx : Local X) (hy : Local Y) {z : ℂ}
    (hs : star (ofQuasi hx.quasi) = z • ofQuasi hx.quasi) (t : ℝ) :
    inner ℂ (vector p 0 (local_mem_span p hx))
      (modeFlow p 0 t (vector p 0 (local_mem_span p hy))) = z * sumOrbit p hx hy t := by
  rw [modeFlow_vector, inner_vector, momentumPair, sumOrbit_real, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [phase_zero_left, one_mul, pairAt, hs, chainCov, chainCov, smul_mul_assoc, map_smul,
    map_smul, smul_eq_mul, smul_eq_mul, mul_sub, mul_assoc]

theorem norm_sumOrbit_real_of_star (hx : Local X) (hy : Local Y) {z : ℂ}
    (hs : star (ofQuasi hx.quasi) = z • ofQuasi hx.quasi) (hz : ‖z‖ = 1) (t : ℝ) :
    ‖sumOrbit p hx hy t‖ ≤ ‖vector p 0 (local_mem_span p hx)‖ *
      ‖vector p 0 (local_mem_span p hy)‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (vector p 0 (local_mem_span p hx))
    (modeFlow p 0 t (vector p 0 (local_mem_span p hy)))
  rwa [inner_local_real p hx hy hs, norm_mul, hz, one_mul, LinearIsometry.norm_map] at h

theorem norm_sumOrbit_delta_strip (hβ : 0 < p.β) (hx : Local X) (hy : Local Y)
    (hX : IsSelfAdjoint (ofQuasi hx.quasi)) (hY : IsSelfAdjoint (ofQuasi hy.quasi))
    (z : ℂ) (hz : z ∈ closedStrip p.β) :
    ‖sumOrbit p hx (hy.delta_local p) z‖ ≤ ‖vector p 0 (local_mem_span p hx)‖ *
      ‖vector p 0 (local_mem_span p (hy.delta_local p))‖ := by
  refine (sumOrbit_strip p hβ hx (hy.delta_local p)).norm_le hβ ?_ ?_ z hz
  · exact norm_sumOrbit_real_of_star p hx _ (z := 1) (by rw [one_smul]; exact hX) norm_one
  · intro t
    rw [← Complex.ofReal_neg, mul_comm]
    exact norm_sumOrbit_real_of_star p (hy.delta_local p) hx (z := -1)
      (by rw [hy.star_delta_of_self p hY, neg_one_smul]) (by simp) (-t)

theorem sumOrbit_vertical_diff (hβ : 0 < p.β) (hx : Local X) (hy : Local Y)
    (hX : IsSelfAdjoint (ofQuasi hx.quasi)) (hY : IsSelfAdjoint (ofQuasi hy.quasi))
    {u : ℝ} (hu : u ∈ Set.Icc 0 p.β) :
    ‖sumOrbit p hx hy (u * Complex.I) - sumOrbit p hx hy 0‖ ≤
      ‖vector p 0 (local_mem_span p hx)‖ * ‖vector p 0 (local_mem_span p (hy.delta_local p))‖ * u := by
  have hc : Convex ℝ (closedStrip p.β) := (convex_Icc ..).linear_preimage Complex.imCLM.toLinearMap
  have h₁ : (0:ℂ) ∈ closedStrip p.β := ⟨le_rfl, hβ.le⟩
  have h₂ : u * Complex.I ∈ closedStrip p.β := by simpa [closedStrip] using hu
  have h := hc.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hx.hasDerivAt_sumOrbit p hy z).hasDerivWithinAt)
    (fun z hz => by
      rw [norm_mul, Complex.norm_I, one_mul]
      exact norm_sumOrbit_delta_strip p hβ hx hy hX hY z hz) h₁ h₂
  rwa [sub_zero, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hu.1] at h

theorem stripAverage_diff (hβ : 0 < p.β) (hx : Local X) (hy : Local Y)
    (hX : IsSelfAdjoint (ofQuasi hx.quasi)) (hY : IsSelfAdjoint (ofQuasi hy.quasi)) :
    |stripAverage p.β (sumOrbit p hx hy) 0 -
      inner ℝ (vector p 0 (local_mem_span p hx)) (vector p 0 (local_mem_span p hy))| ≤
      p.β * ‖vector p 0 (local_mem_span p hx)‖ *
        ‖vector p 0 (local_mem_span p (hy.delta_local p))‖ := by
  have he := inner_local_real p hx hy (z := 1) (by rw [one_smul]; exact hX) 0
  rw [modeFlow_zero,Complex.ofReal_zero,one_mul] at he
  rw [real_inner_eq_re_inner ℂ, he]
  let f := fun u : ℝ => (sumOrbit p hx hy (u * Complex.I)).re
  have hc : Continuous f := Complex.continuous_re.comp
    ((hx.entire_sumOrbit p hy).continuous.comp (Complex.continuous_ofReal.mul continuous_const))
  let M := ‖vector p 0 (local_mem_span p hx)‖ * ‖vector p 0 (local_mem_span p (hy.delta_local p))‖
  have hb (u : ℝ) (hu : u ∈ Set.uIoc 0 p.β) :
      ‖f u - (sumOrbit p hx hy 0).re‖ ≤ M * p.β := by
    rw [Set.uIoc_of_le hβ.le] at hu
    unfold f
    rw [Real.norm_eq_abs, ← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans
      ((sumOrbit_vertical_diff p hβ hx hy hX hY (Set.Ioc_subset_Icc_self hu)).trans
        (mul_le_mul_of_nonneg_left hu.2 (by positivity)))
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable 0 p.β) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, abs_of_pos hβ, Real.norm_eq_abs] at hh
  simp only [stripAverage, Complex.ofReal_zero, zero_add]
  change |p.β⁻¹ * (∫ u in (0:ℝ)..p.β, f u) - (sumOrbit p hx hy 0).re| ≤ _
  rw [← div_eq_inv_mul, div_sub' hβ.ne', abs_div, abs_of_pos hβ, div_le_iff₀ hβ]
  exact hh.trans_eq (by unfold M; ring)

end Hubbard.Line
