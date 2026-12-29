module

public import Hubbard.TraceUnitaryMoments

/-!
# Unitarity on the real spectral axis

For a fixed real spectral parameter the dyadic Euler matrices converge
almost surely. The scalar in the Gram identity tends to one in measure,
so a subsequence identifies the Gram matrix of the same limit.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica

namespace RealMesh

theorem tendsto_total_inMeasure (x : ℝ) :
    TendstoInMeasure prob (total x) atTop (fun _ => 1) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
  have he (N : ℕ) : eLpNorm (total x N - (fun _ => (1:ℝ))) 2 prob =
      ENNReal.ofReal (Real.sqrt (∫ ω, (total x N ω - 1)^2 ∂prob)) := by
    obtain ⟨hi, _, hi₂, _⟩ := total_moments x N
    have hm := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr hi₂
    rw [(hm.sub (memLp_const 1)).eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness)]
    simp only [Pi.sub_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      Real.sqrt_eq_rpow, one_div]
  simp_rw [he]
  simpa using ENNReal.tendsto_ofReal (tendsto_total_sq_error x).sqrt

end RealMesh

/-- For each real parameter, the direct spectral solution preserves the inner product. -/
theorem ae_star_G_mul_G (x : ℝ) :
    ∀ᵐ ω ∂prob, star (G (x:ℂ) 0 ω) * G (x:ℂ) 0 ω = 1 := by
  obtain ⟨ns, hns, hs⟩ := ((RealMesh.tendsto_total_inMeasure x).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))).exists_seq_tendsto_ae
  filter_upwards [ae_tendsto_solution (spectralD (x:ℂ) 0) (spectralV x), hs] with ω hω hscalar
  have ht : Tendsto (fun n => RealMesh.total x (2 ^ ns n) ω) atTop (𝓝 1) := hscalar
  apply Matrix.ext
  intro i j
  have hgram : Tendsto (fun k : ℕ =>
      (star (mesh (2^k) (x:ℂ) 0 ω) * mesh (2^k) (x:ℂ) 0 ω) i j) atTop
      (𝓝 ((star (G (x:ℂ) 0 ω) * G (x:ℂ) 0 ω) i j)) := by
    simp only [Matrix.mul_apply, Matrix.star_apply]
    exact tendsto_finsetSum Finset.univ fun l _ => (hω l i).star.mul (hω l j)
  refine tendsto_nhds_unique (hgram.comp hns.tendsto_atTop) ?_
  simp only [Function.comp_def, RealMesh.star_mesh_mul, Matrix.smul_apply, smul_eq_mul]
  simpa only [Complex.ofReal_one, one_mul] using!
    ht.ofReal.mul_const ((1 : AuxSplit.Mat ℂ) i j)

theorem ae_norm_G_eq_one (x : ℝ) : ∀ᵐ ω ∂prob, ‖G (x:ℂ) 0 ω‖ = 1 := by
  filter_upwards [ae_star_G_mul_G x] with ω h
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← CStarRing.norm_star_mul_self, h,
    norm_one, one_pow]

theorem ae_norm_tr_le_two (x : ℝ) : ∀ᵐ ω ∂prob, ‖tr (x:ℂ) 0 ω‖ ≤ 2 := by
  filter_upwards [ae_norm_G_eq_one x] with ω h
  rw [tr, Matrix.trace]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun i _ =>
    (TraceTensor.norm_entry_le (G (x:ℂ) 0 ω) i i).trans h.le).trans_eq ?_)
  simp

end Hubbard.TraceSystem
