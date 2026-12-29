module

public import Hubbard.LineThreePoint
public import Hubbard.LineEvenLR

/-!
# Centred even approximants to real-time and integrated observables

The same approximation property controls the actual flow and the integral
of the flow. We retain the full family of radii to make operator errors
summable in the translation variable.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open CARTrace

structure BandApprox (p : Model) (t M : ℝ) (A : ChainAlg) : Prop where
  bound : ‖A‖ ≤ M
  approx : ∀ n : ℕ, ∃ U ∈ evenAlg annihilate (around 0 (1+n)),
    state p U = 0 ∧ ‖U‖ ≤ M ∧ ‖A-U‖ ≤ M * Real.exp (8 * Real.exp 1 * |t| - 1 + -(n:ℝ))

namespace BandApprox

variable {p : Model} {t M N : ℝ} {A : ChainAlg} {F : ℕ → ChainAlg}

theorem summable (h : BandApprox p t M A) : Summable (pairAt p A A) := by
  have ha : LR.Approx (0-↑(1:ℕ)) (0+↑(1:ℕ))
      (max M (M * Real.exp (8 * Real.exp 1 * |t| - 1))) A := by
    refine ⟨h.bound.trans (le_max_left ..), fun n => ?_⟩
    obtain ⟨U,hu,_,_,he⟩ := h.approx n
    unfold around at hu
    rw [Nat.cast_add, ← sub_sub, ← add_assoc] at hu
    rw [Real.exp_add, ← mul_assoc] at he
    exact ⟨U,evenAlg_le hu,he.trans (mul_le_mul_of_nonneg_right
      (le_max_right ..) (Real.exp_pos _).le)⟩
  exact (ha.absolute_sum p).1

theorem of_truncations
    (h : LR.Truncations (0-↑(1:ℕ)) (0+↑(1:ℕ)) N
      (N * Real.exp (8 * Real.exp 1 * |t| - 1)) A F)
    (he : ∀ n : ℕ, F n ∈ evenAlg annihilate (Set.Icc (0-↑(1:ℕ)-n) (0+↑(1:ℕ)+n)))
    (ha : state p A = 0) (hM : 2*N ≤ M) : BandApprox p t M A := by
  have hc := h.centre p
  rw [show LR.centred p A = A by simp [LR.centred,ha]] at hc
  refine ⟨hc.bound.trans hM,fun n => ⟨LR.centred p (F n), ?_, LR.state_centred ..,
    (hc.bounded n).trans hM, ?_⟩⟩
  · unfold around
    rw [Nat.cast_add, ← sub_sub, ← add_assoc]
    exact centred_even p (he n)
  · rw [Real.exp_add, ← mul_assoc]
    have hh := hc.error n
    rw [← mul_assoc 2] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le) (Real.exp_pos _).le)

theorem of_flow (ha : A ∈ evenAlg annihilate (around 0 1))
    (ha0 : state p A = 0) (hna : ‖A‖ ≤ 2) (t : ℝ) :
    BandApprox p t (4*(1+|t|)) (flow p t A) := by
  apply of_truncations (LR.flow_truncations p (by decide : (0:ℤ)-↑(1:ℕ) ≤ 0+↑(1:ℕ))
    (evenAlg_le ha) t)
  · intro n
    exact LR.internal_even p t (evenAlg_mono (Set.Icc_subset_Icc (by omega) (by omega)) ha)
  · rw [state_invariant,ha0]
  · linarith [abs_nonneg t]

theorem of_integral (ha : A ∈ evenAlg annihilate (around 0 1))
    (ha0 : state p A = 0) (hna : ‖A‖ ≤ 2) (t : ℝ) :
    BandApprox p t (4*(1+|t|)) (∫ s in (0:ℝ)..t, flow p s A) := by
  have hi := LR.integrated_truncations p (by decide : (0:ℤ)-↑(1:ℕ) ≤ 0+↑(1:ℕ))
    (evenAlg_le ha) t
  rw [mul_right_comm ‖A‖ (Real.exp _)] at hi
  apply of_truncations hi
  · intro n
    exact LR.integral_even (LR.continuous_internal p _ _ A)
      (fun s => LR.internal_even p s (evenAlg_mono (Set.Icc_subset_Icc (by omega) (by omega)) ha)) t
  · rw [← (state p).intervalIntegral_comp_comm ((continuous_flow p A).intervalIntegrable 0 t)]
    simp [state_invariant,ha0]
  · linarith [mul_le_mul_of_nonneg_right hna (abs_nonneg t)]

theorem of_local (ha : A ∈ evenAlg annihilate (around 0 1))
    (ha0 : state p A = 0) (hna : ‖A‖ ≤ 2) : BandApprox p 0 4 A := by
  simpa only [flow_zero,abs_zero,add_zero,mul_one] using of_flow ha ha0 hna 0

end BandApprox
end Hubbard.Line