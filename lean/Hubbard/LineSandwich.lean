module

public import Hubbard.LineSandwichCore
public import Hubbard.LineKMSLocal

/-!
# Asymptotic cyclicity of a cut functional from any KMS functional

An exact finite-box identity places the two half-time orbits on opposite
sides of the same sandwich. Both orbits converge in the infinite algebra.
The middle factor need not converge: the uniform norm estimate for the
sandwich is enough to pass the cyclicity identity through the limit.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

variable {p : Model} {φ : ChainAlg →L[ℂ] ℂ} {X B Z : Family}

/-- A bounded varying middle factor is allowed in a limiting two-sided
linear identity. -/
private theorem tendsto_cyclic_error {x y : ChainAlg} {A C U : ℕ → ChainAlg}
    (he : ∀ z, φ (x * z) = φ (z * y))
    (ha : Tendsto A atTop (𝓝 x)) (hc : Tendsto C atTop (𝓝 y))
    (hu : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ‖U n‖ ≤ M) :
    Tendsto (fun n => φ (A n * U n) - φ (U n * C n)) atTop (𝓝 0) := by
  obtain ⟨M, _, hm⟩ := hu
  have ht : Tendsto (fun n => ‖φ‖ * (‖A n - x‖ * M) + ‖φ‖ * (M * ‖y - C n‖))
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul, mul_zero, add_zero] using
      (((ha.sub_const x).norm.mul_const M).const_mul ‖φ‖).add
        (((hc.const_sub y).norm.const_mul M).const_mul ‖φ‖)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hm, ht.eventually (gt_mem_nhds hε)] with n hn hne
  rw [dist_zero_right, show φ (A n * U n) - φ (U n * C n) =
    φ ((A n - x) * U n) + φ (U n * (y - C n)) by
      rw [sub_mul, mul_sub, map_sub, map_sub, he, sub_add_sub_cancel]]
  refine (norm_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add ?_ ?_) hne)
  · exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_mul_le_of_le le_rfl hn) (norm_nonneg _))
  · exact (φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (norm_mul_le_of_le hn le_rfl) (norm_nonneg _))

namespace IsKMS

variable (hφ : IsKMS p φ) (hβ : 0 < p.β)
include hφ hβ

/-- With no deletions the cut functional tends to the original functional. -/
theorem tendsto_psi_empty (hx : Local X) :
    Tendsto (fun n => psi p φ ∅ n (X n)) atTop (𝓝 (φ (ofQuasi hx.quasi))) := by
  have h := φ.continuous.continuousAt.tendsto.comp
    (hx.act_quasi p ((p.β : ℂ)/2)).tendsto_boxEmbed
  rw [hφ.half_invariant hβ hx] at h
  simpa only [psi, Finset.sdiff_empty, sandwich_full, Function.comp_def] using h

/-- The middle observable is allowed to vary, provided its transformed
norm is bounded. This includes every fixed local family. -/
theorem tendsto_psi_cyclic_of_bounded (D : Finset ℤ) (hb : Local B) (Z : Family)
    (hz : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ‖sandwich p n (box n \ D) (Z n)‖ ≤ M) :
    Tendsto (fun n => psi p φ D n (B n * Z n) -
      psi p φ D n (Z n * conj p (-(p.β : ℂ)) n (box n \ D) (B n))) atTop (𝓝 0) := by
  let U (n : ℕ) := boxEmbed n (sandwich p n (box n \ D) (Z n))
  have hu : ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ‖U n‖ ≤ M := by
    simpa only [U, norm_boxEmbed] using hz
  have h := tendsto_cyclic_error (hφ.half_identity hβ hb)
    (hb.act_quasi p ((p.β : ℂ)/2)).tendsto_boxEmbed
    (hb.act_quasi p (-((p.β : ℂ)/2))).tendsto_boxEmbed hu
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [psi, U]
  rw [sandwich_right p n _ B, sandwich_left p n _ B, map_mul (boxEmbed n), map_mul (boxEmbed n)]

/-- Asymptotic KMS identity for the cut Hamiltonian and two local observables. -/
theorem tendsto_psi_cyclic (D : Finset ℤ) (hb : Local B) (hz : Local Z) :
    Tendsto (fun n => psi p φ D n (B n * Z n) -
      psi p φ D n (Z n * conj p (-(p.β : ℂ)) n (box n \ D) (B n))) atTop (𝓝 0) :=
  hφ.tendsto_psi_cyclic_of_bounded hβ D hb Z (hz.sandwich_bounded p D)

end IsKMS

end Hubbard.Line
