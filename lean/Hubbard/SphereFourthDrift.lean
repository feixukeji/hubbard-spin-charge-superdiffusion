module

public import Hubbard.SphereEvolution
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Right derivatives and comparison for expected drifts

The forward remainder in `Drift` controls the right derivative directly.
An upper bound on the drift therefore gives comparison with an affine
function without any continuity hypothesis on the drift itself.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Sphere.Drift

variable {f b : ℝ → ℝ}

theorem right_derivative (h : Drift f b) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt f (b s) (Set.Ici s) s := by
  obtain ⟨C, _, hC⟩ := h s hs
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left]
  have ht : Tendsto (fun t : ℝ => Real.sqrt (t-s) * C) (𝓝[>] s) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => Real.sqrt (t-s) * C) := by fun_prop
    simpa using (hc.continuousWithinAt (s := Set.Ioi s) (x := s)).tendsto
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero_norm' ?_ ht)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_add_one s))] with t hst ht'
  rw [norm_norm, Real.norm_eq_abs]
  exact (hC s t hs le_rfl hst (Set.mem_Iio.mp ht').le).2

theorem le_of_bound (h : Drift f b) {t D : ℝ} (ht : 0 ≤ t)
    (hb : ∀ s ∈ Set.Icc 0 t, b s ≤ D) : f t ≤ f 0 + t*D := by
  have hc : ContinuousOn f (Set.Icc 0 t) := h.continuous.mono fun _ hs => hs.1
  have hd (x : ℝ) : HasDerivAt (fun s => f 0 + s*D) D x := by
    simpa only [one_mul] using ((hasDerivAt_id' x).mul_const D).const_add (f 0)
  exact image_le_of_deriv_right_le_deriv_boundary (f' := b)
    (B := fun s => f 0 + s*D) (B' := fun _ => D) hc
    (fun s hs => h.right_derivative hs.1) (by simp) (by fun_prop)
    (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => hb s ⟨hs.1, hs.2.le⟩)
    (show t ∈ Set.Icc 0 t from ⟨ht, le_rfl⟩)

end Hubbard.Sphere.Drift
