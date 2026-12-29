module

public import Hubbard.LineSpinMomentum
public import Hubbard.LineMomentumNorm
public import Hubbard.LineRotationMomentum

/-!
# Small momentum for all three spin components

The integral is formed directly in the infinite CAR algebra. The uniform
constant is fixed by the same longitudinal Gibbs current at time scale one.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open CARTrace

variable (p : Model)

theorem momentumNorm_integrated_axis (hf : p.h = 0) (a : Axis) (k u : ℝ) :
    momentumNorm p k (∫ s in (0:ℝ)..u, flow p s (currentAxis a 0)) =
      ‖integrated (fun s => modeFlow p k s (currentMode p .spin k)) u‖ := by
  rw [momentumNorm_integrated p k (evenAlg_le (currentAxis_even a 0))]
  exact norm_integrated_currentAxis p hf a k u

theorem axis_momentum_bound (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : Axis, ∀ T : ℝ, 1 ≤ T → ∀ u ∈ Set.Icc 0 T, ∀ k : ℝ,
      momentumNorm p k (∫ s in (0:ℝ)..u, flow p s (currentAxis a 0)) ≤
        C * (1 + T * |k|) * GNS.W p .spin T := by
  obtain ⟨C,hC,h⟩ := spin_momentum_bound p hβ hf hU
  refine ⟨C,hC,fun a T hT u hu k => ?_⟩
  rw [momentumNorm_integrated_axis p hf]
  exact h T hT u hu k

end Hubbard.Line
