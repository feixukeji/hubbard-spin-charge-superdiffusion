module

public import Hubbard.LineMomentumLipschitz
public import Hubbard.LineYangianTests

/-!
# The small-momentum bound for the infinite-volume spin current

The fixed positive lower bound used here comes from the microscopic
Yangian overlap in the same Gibbs state.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line

variable (p : Model)

namespace GNS

def momentumConstant (q : Channel) : ℝ :=
  max 1 (2 * (currentModulus p q / W p q 1 + modulus p))

theorem momentumConstant_pos (q : Channel) : 0 < momentumConstant p q :=
  zero_lt_one.trans_le (le_max_left ..)

theorem currentMode_le (q : Channel) (h : 0 < W p q 1)
    {T u : ℝ} (hT : 1 ≤ T) (hu : u ∈ Set.Icc 0 T) (k : ℝ) :
    ‖integrated (fun s => modeFlow p k s (currentMode p q k)) u‖ ≤
      momentumConstant p q * (1 + T * |k|) * W p q T := by
  have h₁ := W_mono p q zero_le_one hT
  have h₂ := mul_le_mul_of_nonneg_left h₁ (div_nonneg (currentModulus_nonneg p q) h.le)
  rw [div_mul_cancel₀ _ h.ne'] at h₂
  have h₃ : 2 * (currentModulus p q + modulus p * W p q T) ≤
      momentumConstant p q * W p q T := by
    calc
      _ ≤ 2 * (currentModulus p q / W p q 1 + modulus p) * W p q T := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (W_nonneg p q T)
  have h₄ := mul_le_mul_of_nonneg_right h₃
    (mul_nonneg (zero_le_one.trans hT) (abs_nonneg k))
  have h₅ : W p q T ≤ momentumConstant p q * W p q T :=
    le_mul_of_one_le_left (W_nonneg p q T) (le_max_left ..)
  exact (currentMode_bound p q k hT hu).trans (by linarith)

end GNS

/-- The constant is uniform in the observation time, integration endpoint
and all real momenta. -/
theorem spin_momentum_bound (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ u ∈ Set.Icc 0 T, ∀ k : ℝ,
      ‖integrated (fun s => modeFlow p k s (currentMode p .spin k)) u‖ ≤
        C * (1 + T * |k|) * Real.sqrt (Estar (diffusion (lineCurrent p .spin)) T) := by
  have h : 0 < GNS.W p .spin 1 := Real.sqrt_pos.mpr (Estar_spin_pos p hβ hf hU zero_lt_one)
  exact ⟨_, GNS.momentumConstant_pos p .spin, fun _ hT _ hu k =>
    GNS.currentMode_le p .spin h hT hu k⟩

theorem spin_momentumPair_bound (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ u ∈ Set.Icc 0 T, ∀ k : ℝ,
      ‖momentumPair p k (∫ s in (0:ℝ)..u, flow p s (currentOp .spin 0))
        (∫ s in (0:ℝ)..u, flow p s (currentOp .spin 0))‖ ≤
        C * (1 + T * |k|) ^ 2 * Estar (diffusion (lineCurrent p .spin)) T := by
  obtain ⟨C,hC,h⟩ := spin_momentum_bound p hβ hf hU
  refine ⟨C^2, by positivity, fun T hT u hu k => ?_⟩
  have hb := pow_le_pow_left₀ (norm_nonneg _) (h T hT u hu k) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Estar_spin_pos p hβ hf hU (zero_lt_one.trans_le hT)).le] at hb
  rw [GNS.momentumPair_integrated_current, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  exact hb

end Hubbard.Line
