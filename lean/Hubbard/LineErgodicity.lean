module

public import Hubbard.LineCenteredGNS
public import Hubbard.LineMomentumBound
public import Hubbard.LineFaithful
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Spatial mixing and ergodicity of the infinite Gibbs state

The summable estimate on every finite CAR interval first gives decay
of all matrix coefficients on a dense subspace. Uniform isometry of
the translates allows passage to the completed covariance Hilbert
space. In particular there are no translation-invariant vectors there.
Faithfulness identifies exactly the constants in the covariance kernel.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line
open CARTrace
variable (p : Model)
namespace GNS

private theorem closed_mixing_left (v : Space p) :
    IsClosed {u : Space p | Tendsto (fun x => inner ℂ u (shift p x v)) cofinite (𝓝 0)} := by
  have he : Equicontinuous (fun x u => inner ℂ u (shift p x v)) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => r * ‖v‖)
      (by simpa using ((tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).mul_const ‖v‖)) _ ?_
    intro u w x
    rw [dist_eq_norm, ← inner_sub_left, dist_eq_norm]
    simpa only [LinearIsometry.norm_map] using norm_inner_le_norm (𝕜 := ℂ) (u-w) (shift p x v)
  exact he.isClosed_setOfPred_tendsto (f := fun _ => (0:ℂ)) continuous_const

private theorem closed_mixing_right (u : Space p) :
    IsClosed {v : Space p | Tendsto (fun x => inner ℂ u (shift p x v)) cofinite (𝓝 0)} := by
  have he : Equicontinuous (fun x v => inner ℂ u (shift p x v)) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r : ℝ => ‖u‖ * r)
      (by simpa using ((tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).const_mul ‖u‖)) _ ?_
    intro v w x
    rw [dist_eq_norm, ← inner_sub_right, ← map_sub, dist_eq_norm]
    simpa only [LinearIsometry.norm_map] using norm_inner_le_norm (𝕜 := ℂ) u (shift p x (v-w))
  exact he.isClosed_setOfPred_tendsto (f := fun _ => (0:ℂ)) continuous_const

/-- Decay as the displacement leaves every finite subset of the integers. -/
theorem shift_mixing (u v : Space p) :
    Tendsto (fun x => inner ℂ u (shift p x v)) cofinite (𝓝 0) := by
  refine induction_local p u (closed_mixing_left p v) fun l r A ha => ?_
  refine induction_local p v (closed_mixing_right p (ket p A)) fun l' r' B hb => ?_
  have ha' : A ∈ alg annihilate (Set.Icc (min l l') (max r r')) :=
    alg_mono (Set.Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)) ha
  have hb' : B ∈ alg annihilate (Set.Icc (min l l') (max r r')) :=
    alg_mono (Set.Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)) hb
  simp only [shift_ket, inner_ket]
  exact (summable_chainCov_Icc p ha' hb').tendsto_cofinite_zero

theorem shift_invariant_iff (u : Space p) : (∀ x, shift p x u = u) ↔ u = 0 := by
  refine ⟨fun hu => ?_,fun h x => by rw [h,map_zero]⟩
  have ht := shift_mixing p u u
  simp only [hu] at ht
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp (tendsto_nhds_unique tendsto_const_nhds ht)

theorem ket_eq_zero_iff (A : ChainAlg) :
    ket p A = 0 ↔ A = state p A • (1 : ChainAlg) := by
  rw [← norm_eq_zero,norm_ket_centred,stateNorm_eq_zero_iff,LR.centred,sub_eq_zero]

end GNS

theorem chainCov_mixing (A B : ChainAlg) :
    Tendsto (fun x => chainCov p A (translate x B)) cofinite (𝓝 0) := by
  simpa only [GNS.shift_ket,GNS.inner_ket,star_star] using
    GNS.shift_mixing p (GNS.ket p (star A)) (GNS.ket p B)

theorem state_mixing (A B : ChainAlg) :
    Tendsto (fun x => state p (A * translate x B)) cofinite (𝓝 (state p A * state p B)) := by
  simpa only [chainCov,state_translate,sub_add_cancel,zero_add] using
    (chainCov_mixing p A B).add_const (state p A * state p B)

/-- Every fully translation-invariant observable is scalar. -/
theorem translate_invariant_iff (A : ChainAlg) :
    (∀ x, translate x A = A) ↔ A = state p A • (1 : ChainAlg) := by
  refine ⟨fun h => (GNS.ket_eq_zero_iff p A).mp
    ((GNS.shift_invariant_iff p _).mp (fun x => by rw [GNS.shift_ket,h])),fun h x => ?_⟩
  calc
    translate x A = translate x (state p A • (1 : ChainAlg)) := congrArg (translate x) h
    _ = A := by rw [map_smul,map_one,← h]

end Hubbard.Line
