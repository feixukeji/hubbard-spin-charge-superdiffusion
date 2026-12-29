module

public import Hubbard.LineCutPrimitive
public import Hubbard.LineAxisMomentum
public import Hubbard.LineBandTail
public import Hubbard.LineBandTime

/-!
# Displaced products with one integrated current

This is the uniform estimate used for both terms after integration by
parts. The factor at momentum zero is bounded below at time scale one
using the physical overlap. This allows absorption of the absolute
four-point remainder even for a short integration interval.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line
open CARTrace

private theorem scale_product_bound {x y C W w L E A S d : ℝ}
    (ha : 0 < A) (hs : 0 ≤ S) (hw : 0 < w) (hW : w ≤ W) (hS : S ≤ A)
    (he : E * y^2 ≤ A) (hd : d * y^2 ≤ 1)
    (hx : x^2 ≤ 2*(C*W*L)^2 * E + S^2 * d) :
    x * y ≤ Real.sqrt (2*(C*L)^2*A + (A/w)^2) * W := by
  have hw' : 0 < W := hw.trans_le hW
  have h₁ : S ≤ (A/w) * W :=
    hS.trans ((div_mul_cancel₀ A hw.ne').ge.trans
      (mul_le_mul_of_nonneg_left hW (by positivity)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ (2*(C*W*L)^2 * E + S^2 * d) * y^2 :=
      mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    _ = 2*(C*W*L)^2 * (E*y^2) + S^2 * (d*y^2) := by ring
    _ ≤ 2*(C*W*L)^2 * A + S^2 * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
        (mul_le_mul_of_nonneg_left hd (sq_nonneg _))
    _ ≤ 2*(C*W*L)^2 * A + ((A/w)*W)^2 * 1 := by gcongr
    _ = _ := by ring

theorem cutSpinEnd_even (diff : Bool) (b : Axis) :
    cutSpinEnd diff b ∈ evenAlg annihilate (around 0 1) := by
  cases diff
  · exact spinAxis_even b 0
  · exact currentAxis_even b 0

theorem norm_cutSpinEnd (diff : Bool) (b : Axis) :
    ‖cutSpinEnd diff b‖ ≤ 2 := by
  cases diff
  · exact norm_spinAxis_le b 0
  · exact norm_currentAxis_le b 0

variable (p : Model)

theorem state_cutSpinEnd (hf : p.h = 0) (diff : Bool) (b : Axis) :
    state p (cutSpinEnd diff b) = 0 := by
  cases diff
  · exact state_spinAxis p b 0 hf
  · exact state_currentAxis p b 0

theorem cutTerm_bound (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℕ in atTop,
      ∀ t ∈ Set.Icc (0:ℝ) R, 96 * (8 * Real.exp 1 * |t|) ≤ (R:ℝ) →
      ∀ diff pos a b, momentumNorm p 0 (cutTerm p diff pos R a b t) *
        (Real.sqrt R * bandLoss diff R) ≤ K * GNS.W p .spin R := by
  obtain ⟨C,hc,h⟩ := axis_momentum_bound p hβ hf hU
  obtain ⟨A,ha,hA⟩ := cutBand_energy
  have hw : 0 < GNS.W p .spin 1 := Real.sqrt_pos.mpr (Estar_spin_pos p hβ hf hU zero_lt_one)
  have hl := bandLocal_pos p
  refine ⟨Real.sqrt (2*(C*bandLocal p)^2*A + (A/GNS.W p .spin 1)^2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 36, band_tail_small p] with R hr ht
  intro t hs he diff pos a b
  have hr₀ : 0 < R := by omega
  have hr₁ : 1 ≤ (R:ℝ) := by exact_mod_cast hr₀
  have hW := GNS.W_mono p .spin zero_le_one hr₁
  have hv := bandWeight_zero diff pos hr₀
  have hB := band_estimate hv (fun _ hr _ hs => cutBand_sign pos hr hs)
    (fun _ hr => (cutBand_diameter pos hr).1) hr he (currentAxis_even a 0)
    (state_currentAxis p a 0) (norm_currentAxis_le a 0) (cutSpinEnd_even diff b)
    (state_cutSpinEnd p hf diff b) (norm_cutSpinEnd diff b) (h a R hr₁ t hs)
  obtain ⟨h₁,h₂⟩ := hA hr₀ diff pos
  refine scale_product_bound ha (Finset.sum_nonneg fun _ _ => norm_nonneg _) hw hW h₁ h₂ ?_ hB
  have hp := bandRate_pos p
  have hm := bandMass_pos p
  apply le_trans _ (ht t (by rw [abs_of_nonneg hs.1]; exact hs.2))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h₃ := bandLoss_bounds diff hr₀
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), show (R:ℝ)^3 = R * (R:ℝ)^2 by ring]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans h₃.1) h₃.2 2) (Nat.cast_nonneg _)

/-- Static version for the unsmeared generator. -/
theorem cutPair_static_bound (hf : p.h = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℕ in atTop, ∀ pos a b,
      ‖cutPairVector p pos a b R‖ * Real.sqrt R ≤ K := by
  obtain ⟨A,ha,hA⟩ := cutBand_energy
  have hl := bandLocal_pos p
  refine ⟨Real.sqrt (bandLocal p^4 * A + A^2), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 36, band_tail_small p] with R hr ht
  intro pos a b
  have hr₀ : 0 < R := by omega
  have hr₁ : 1 ≤ (R:ℝ) := by exact_mod_cast hr₀
  have hB := band_estimate_static (D := cutBand pos R) (cutWeight pos R)
    (fun _ hr _ hs => cutBand_sign pos hr hs)
    (fun _ hr => (cutBand_diameter pos hr).1) hr (currentAxis_even a 0)
    (state_currentAxis p a 0) (norm_currentAxis_le a 0) (spinAxis_even b 0)
    (state_spinAxis p b 0 hf) (norm_spinAxis_le b 0)
  obtain ⟨h₁,h₂⟩ := hA hr₀ false pos
  simp only [bandEnergy, bandWeight, bandLoss, Bool.false_eq_true, ↓reduceIte, mul_one,
    Real.sq_sqrt (Nat.cast_nonneg _)] at h₁ h₂
  have h₃ : (∑ i ∈ cutBand pos R, ‖cutWeight pos R i‖^2) * (R:ℝ) ≤ A :=
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (Nat.cast_nonneg _)) h₂
  have hp := bandRate_pos p
  have hm := bandMass_pos p
  have h₄ := ht 0 (by simp)
  simp only [abs_zero, add_zero, mul_one] at h₄
  have hd : bandRate p ^ R * bandMass p * (800 * 4^4) * (R:ℝ) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hr₁ (by decide : 3 ≠ 0))
      (by positivity)) h₄
  rw [cutPairVector, ← momentumNorm_vector, cutPair]
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)).trans ?_
  rw [add_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity))
    ((mul_le_of_le_one_right (sq_nonneg _) hd).trans (pow_le_pow_left₀
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) h₁ 2))

end Hubbard.Line
