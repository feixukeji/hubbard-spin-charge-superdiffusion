module

public import Hubbard.TraceContinuousDyadic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Independent Brownian motions on the original space

The limiting path in each direction is a measurable function of that
direction alone. Pathwise convergence on the dyadic full-measure set
and mean-square convergence to the original coordinate agree at each
fixed time by uniqueness of limits in measure.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace Hubbard.TraceBrownian
open Hubbard.TraceBrownian.Dyadic

/-- Left dyadic limits on the same space as the three coordinate processes. -/
def W (a : Fin 3) (t : ℝ≥0) (ω : Ω) : ℝ := pathLimit (ω a) t

@[fun_prop] theorem measurable_W (a : Fin 3) (t : ℝ≥0) : Measurable (W a t) :=
  (measurable_pi_apply t).comp (measurable_pathLimit.comp (measurable_pi_apply a))

theorem iIndepFun_W : iIndepFun (fun a ω t => W a t ω) prob :=
  iIndepFun_B.comp (fun _ => pathLimit) (fun _ => measurable_pathLimit)

/-- One exceptional null set suffices for all directions and all integer horizons. -/
theorem ae_regular : ∀ᵐ ω ∂prob, ∀ a : Fin 3, Regular (ω a) :=
  ae_all_iff.mpr fun a => ae_all_iff.mpr fun K => ae_edges a K

theorem ae_dyadic_edges :
    ∀ᵐ ω ∂prob, ∀ (a : Fin 3) (K : ℕ), ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, k < K * 2^m →
      |B a (node m (k+1)) ω - B a (node m k) ω| ≤ (2:ℝ) ^ (-(m:ℝ) / 8) := by
  filter_upwards [ae_regular] with ω h
  intro a K
  filter_upwards [h a K] with m hm
  intro k hk
  rw [abs_sub_comm, ← Real.dist_eq, ← ratio_pow]
  exact hm k hk

theorem ae_tendstoUniformlyOn_W :
    ∀ᵐ ω ∂prob, ∀ (a : Fin 3) (T : ℝ≥0),
      TendstoUniformlyOn (fun m t => B a (left m t) ω) (fun t => W a t ω) atTop (Set.Iic T) :=
  ae_regular.mono fun _ h a T => (h a).uniform T

theorem ae_continuous_W : ∀ᵐ ω ∂prob, ∀ a : Fin 3, Continuous (fun t => W a t ω) :=
  ae_regular.mono fun _ h a => (h a).continuous

theorem B_sub_eLpNorm_two (a : Fin 3) (s t : ℝ≥0) :
    eLpNorm (B a s - B a t) 2 prob = ENNReal.ofReal (Real.sqrt (dist s t)) := by
  have hm : MemLp (B a s - B a t) 2 prob :=
    ((isPreBrownianReal_B a).hasLaw_sub s t).memLp (memLp_id_gaussianReal' _ (by finiteness))
  have h : (∫ ω, dist (B a s ω) (B a t ω) ^ 2 ∂prob) = dist s t := by
    simpa [Line.Gaussian.pairing] using B_dist_moment a s t 1
  rw [hm.eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness)]
  simp only [ENNReal.toReal_ofNat, Pi.sub_apply, ← dist_eq_norm, Real.rpow_two, h,
    Real.sqrt_eq_rpow, one_div]

theorem tendsto_B_left_L2 (a : Fin 3) (t : ℝ≥0) :
    Tendsto (fun m => eLpNorm (B a (left m t) - B a t) 2 prob) atTop (𝓝 0) := by
  simp_rw [B_sub_eLpNorm_two]
  simpa using ENNReal.tendsto_ofReal (tendsto_iff_dist_tendsto_zero.mp (tendsto_left t)).sqrt

/-- The modification identity is for each fixed time, with no countability assumption on time. -/
theorem W_ae_eq_B (a : Fin 3) (t : ℝ≥0) : W a t =ᵐ[prob] B a t := by
  have hw : TendstoInMeasure prob (fun m => B a (left m t)) atTop (W a t) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => (measurable_B a _).aestronglyMeasurable)
      (ae_regular.mono fun _ h => (h a).tendsto t)
  exact tendstoInMeasure_ae_unique hw
    (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0) (tendsto_B_left_L2 a t))

theorem isBrownianReal_W (a : Fin 3) : IsBrownianReal (W a) prob where
  toIsPreBrownianReal := (isPreBrownianReal_B a).congr fun t => (W_ae_eq_B a t).symm
  cont := ae_continuous_W.mono fun _ h => h a

end Hubbard.TraceBrownian
