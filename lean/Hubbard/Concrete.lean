module

public import Hubbard.Main
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory Asymptotics
namespace Hubbard

/-- A completely explicit current-test package for a constant nonzero orbit.
The construction is a sanity-check witness for the vector-level interface. -/
def MicroscopicCurrentVectorInput.of_constant
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {v : V} (hv : v ≠ 0) :
    MicroscopicCurrentVectorInput (fun _ : ℝ => v) := by
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have horbit : Orbit (fun _ : ℝ => v) := by
    refine ⟨continuous_const, ?_⟩
    intro s
    refine ⟨LinearIsometry.id, ?_⟩
    intro t
    simp
  have hmotion : Motion (diffusion (fun _ : ℝ => v)) := horbit.motion
  refine
    { b := ‖v‖ ^ 2
      hb := sq_pos_of_pos hvn
      C := 2 * ‖v‖
      hC := by positivity
      R₀ := 1
      hR₀ := by norm_num
      direct := ?_
      averaged := ?_ }
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    refine ⟨⟨v, ?_, ?_⟩⟩
    · have hsqrt : 1 ≤ Real.sqrt T := (Real.one_le_sqrt).2 hT
      have hmul : ‖v‖ ≤ ‖v‖ * Real.sqrt T := by
        exact (le_mul_of_one_le_right (norm_nonneg v) hsqrt)
      nlinarith [hmul]
    · intro s hs
      simp [real_inner_self_eq_norm_sq]
  · intro R hR
    refine ⟨⟨(2 : ℝ) • v, 0, ?_, ?_, ?_, ?_⟩⟩
    · have hsqrt : 1 ≤ Real.sqrt R := (Real.one_le_sqrt).2 hR
      have hmul : 2 * ‖v‖ ≤ (2 * ‖v‖) * Real.sqrt R := by
        exact (le_mul_of_one_le_right (by positivity) hsqrt)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact hmul
    · change 2 * ‖v‖ ^ 2 ≤ inner ℝ ((2 : ℝ) • v) v
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    · have hE : 0 ≤ Estar (diffusion (fun _ : ℝ => v)) R :=
        hmotion.Estar_nonneg (by linarith)
      simp only [norm_zero, zero_mul]
      exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    · intro s hs
      simp

/-- The associated abstract current-test certificate for the constant trajectory. -/
def MicroscopicCurrentTest.of_constant
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {v : V} (hv : v ≠ 0) :
    MicroscopicCurrentTest (fun _ : ℝ => v) :=
  (MicroscopicCurrentVectorInput.of_constant hv).toMicroscopicCurrentTest

lemma MicroscopicCurrentVectorInput.of_constant_toCurrentTests
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {v : V} (hv : v ≠ 0) :
    CurrentTests (fun _ : ℝ => v) := by
  exact (MicroscopicCurrentVectorInput.of_constant hv).toCurrentTests

/-- Exponential decay dominates every real power at infinity. -/
lemma eventually_exp_neg_mul_rpow_le
    {a b : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ᶠ R : ℝ in atTop,
      Real.exp (-a * R) ≤ C * R ^ b := by
  obtain ⟨C, hC, hbound⟩ :=
    Asymptotics.isBigO_iff'.mp
      (isLittleO_exp_neg_mul_rpow_atTop ha b).isBigO
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with R hR hRpos
  simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
    abs_of_nonneg (Real.rpow_nonneg hRpos.le _)] using hR

/-- A clustered defect has an eventual power bound without assuming a global
power domination constant. -/
lemma DefectExponentialClustering.eventual_power_domination
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {defect : ℝ → ℝ → V}
    (h : DefectExponentialClustering defect) {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, ∀ᶠ R : ℝ in atTop,
      h.A * Real.exp (-h.ξ * R) ≤ C * R ^ (-κ / 2) := by
  obtain ⟨C, hC, hbound⟩ :=
    eventually_exp_neg_mul_rpow_le (a := h.ξ) (b := -κ / 2) h.ξ_pos
  have hprod : 0 ≤ h.A * C := mul_nonneg h.A_nonneg hC.le
  refine ⟨h.A * C + 1, by linarith, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with R hR hRpos
  have hrpow : 0 ≤ R ^ (-κ / 2) := Real.rpow_nonneg hRpos.le _
  calc
    h.A * Real.exp (-h.ξ * R) ≤ h.A * (C * R ^ (-κ / 2)) :=
      mul_le_mul_of_nonneg_left hR h.A_nonneg
    _ ≤ (h.A * C + 1) * R ^ (-κ / 2) := by
      nlinarith [mul_nonneg h.A_nonneg (mul_nonneg hC.le hrpow)]

end Hubbard

