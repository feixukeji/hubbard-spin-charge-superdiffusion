module

public import Hubbard.LineCutEstimate

/-!
# The microscopic endpoint estimate and the two current tests

The increment of the Yangian is estimated in the zero-momentum norm by
four oriented current-spin pairs. The differentiated bands cost an extra
factor 1/R, which compensates for the time integral of length at most R.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory

namespace Hubbard.Line

/-- A fixed positive time fraction, independent of the model and the scale. -/
def cutFraction : ℝ := min 1 (96 * (8 * Real.exp 1))⁻¹

theorem cutFraction_pos : 0 < cutFraction := by unfold cutFraction; positivity

theorem cutFraction_le_one : cutFraction ≤ 1 := min_le_left ..

theorem cutFraction_small : 96 * (8 * Real.exp 1 * cutFraction) ≤ 1 := by
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity :
    0 ≤ 96 * (8 * Real.exp 1))).trans_eq (mul_inv_cancel₀ (by positivity))

theorem cutFraction_window {R t : ℝ} (ht : t ∈ Set.Icc 0 (cutFraction * R)) (hr : 0 ≤ R) :
    t ∈ Set.Icc 0 R ∧ 96 * (8 * Real.exp 1 * |t|) ≤ R := by
  refine ⟨⟨ht.1, ht.2.trans (mul_le_of_le_one_left hr cutFraction_le_one)⟩, ?_⟩
  rw [abs_of_nonneg ht.1]
  calc
    _ ≤ 96 * (8 * Real.exp 1 * (cutFraction * R)) := by gcongr; exact ht.2
    _ = 96 * (8 * Real.exp 1 * cutFraction) * R := by ring
    _ ≤ R := mul_le_of_le_one_left hr cutFraction_small

variable (p : Model)

def integrateMode (T : ℝ) : LineHilbert p →ₗ[ℂ] LineHilbert p where
  toFun X := integrated (fun s => modeFlow p 0 s X) T
  map_add' X Y := by
    simp only [integrated, map_add]
    exact intervalIntegral.integral_add
      ((continuous_modeFlow p 0 X).intervalIntegrable _ _)
      ((continuous_modeFlow p 0 Y).intervalIntegrable _ _)
  map_smul' z X := by
    simp only [integrated, map_smul, RingHom.id_apply, intervalIntegral.integral_smul]

/-- This bound is uniform throughout the allowed time window. -/
theorem integrate_cutPair_bound (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℕ in atTop, ∀ T ∈ Set.Icc 0 (cutFraction * R),
      ∀ pos a b, ‖integrateMode p T (cutPairVector p pos a b R)‖ * Real.sqrt R ≤
        K * GNS.W p .spin R := by
  obtain ⟨C,hc,h⟩ := cutTerm_bound p hβ hf hU
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),h] with R hr hR
  intro T hT pos a b
  have hr' : (0:ℝ) < R := by positivity
  have ht := cutFraction_window hT hr'.le
  have h₁ := hR T ht.1 ht.2 false pos a b
  simp only [bandLoss, Bool.false_eq_true, ↓reduceIte, mul_one] at h₁
  have h₂ (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      momentumNorm p 0 (cutTerm p true pos R a b s) ≤
        C * GNS.W p .spin R / (Real.sqrt R * R) := by
    have hu := cutFraction_window (Set.mem_Icc.mpr ⟨hs.1,hs.2.trans hT.2⟩) hr'.le
    exact (le_div_iff₀ (by positivity)).mpr (hR s hu.1 hu.2 true pos a b)
  have h₃ := momentumNorm_integral_bandProduct_le p (cutBand pos R)
    (bandWeight true pos R) (currentAxis_even a 0) (cutSpinEnd_even true b) hT.1 0 h₂
  have hw := GNS.W_nonneg p .spin R
  change ‖integrated (fun s => modeFlow p 0 s (cutPairVector p pos a b R)) T‖ * _ ≤ _
  rw [cutPairVector_norm, integrated_cutPair p pos a b hf hr]
  have hfalse := regular_bandProduct_integral p (cutBand pos R) (bandWeight false pos R)
    (currentAxis_even a 0) (cutSpinEnd_even false b) hT.1
  have htrue := regular_integral_bandProduct p (cutBand pos R) (bandWeight true pos R)
    (currentAxis_even a 0) (cutSpinEnd_even true b) hT.1
  refine (mul_le_mul_of_nonneg_right (momentumNorm_sub_le p 0 hfalse htrue)
    (Real.sqrt_nonneg _)).trans ?_
  rw [add_mul]
  have hi := mul_le_mul_of_nonneg_right
    (h₃.trans (mul_le_mul_of_nonneg_left ht.1.2 (by positivity))) (Real.sqrt_nonneg R)
  refine (add_le_add h₁ hi).trans_eq ?_
  have hs := Real.sqrt_pos.mpr hr'
  field_simp
  ring

private theorem two_cross_bound {V : Type*} [NormedAddCommGroup V]
    (f : Bool → Axis → Axis → V) {D K : ℝ} (hd : 0 ≤ D)
    (h : ∀ pos a b, ‖f pos a b‖ * D ≤ K) :
    ‖(f true .x .y - f true .y .x) + (f false .x .y - f false .y .x)‖ * D ≤ 4*K := by
  refine (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))) hd).trans ?_
  simp only [add_mul]
  exact (add_le_add (add_le_add (h true .x .y) (h true .y .x))
    (add_le_add (h false .x .y) (h false .y .x))).trans_eq (by ring)

/-- In particular the equal-time Yangian derivative vanishes at scale 1/√R. -/
theorem cutDY_bound (hf : p.h = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ‖cutDY p R‖ * Real.sqrt R ≤ C := by
  obtain ⟨K,hk,h⟩ := cutPair_static_bound p hf
  refine ⟨4*K,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), h] with R hr hR
  rw [cutDY_eq_pairs p hr]
  exact two_cross_bound (fun pos a b => cutPairVector p pos a b R) (Real.sqrt_nonneg _) hR

theorem cutY_increment_window (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ R : ℕ in atTop, ∀ T ∈ Set.Icc 0 (cutFraction * R),
      ‖modeFlow p 0 T (cutY p R) - cutY p R‖ * Real.sqrt R ≤
        K * Real.sqrt (Estar (diffusion (lineCurrent p .spin)) R) := by
  obtain ⟨C,hc,h⟩ := integrate_cutPair_bound p hβ hf hU
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ), h] with R hr hR
  intro T ht
  have hd : modeFlow p 0 T (cutY p R) - cutY p R = integrateMode p T (cutDY p R) :=
    ((cutY_generator p hf hU hr).integral_eq T).symm
  rw [hd, cutDY_eq_pairs p hr, map_add, map_sub, map_sub, mul_assoc]
  exact two_cross_bound (fun pos a b => integrateMode p T (cutPairVector p pos a b R))
    (Real.sqrt_nonneg _) (hR T ht)

theorem incrementBound (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0) : IncrementBound p := by
  obtain ⟨K,hk,h⟩ := cutY_increment_window p hβ hf hU
  refine ⟨cutFraction,cutFraction_pos,cutFraction_small,K,hk,?_⟩
  filter_upwards [h] with R hR
  exact hR _ ⟨mul_nonneg cutFraction_pos.le (Nat.cast_nonneg _),le_rfl⟩

/-- The microscopic vectors for the interacting chain. Both families are
constructed from the actual cutoff and the same Hamiltonian evolution. -/
def yangianVectors (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    MicroscopicCurrentVectorInput (lineCurrent p .spin) :=
  yangianVectorsOfIncrement p hβ hf hU (incrementBound p hβ hf hU)

theorem currentTests (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    CurrentTests (lineCurrent p .spin) :=
  (yangianVectors p hβ hf hU).toCurrentTests

theorem line_criterion (hβ : 0 ≤ p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    Criterion (lineDiffusion p .spin) := by
  rw [← lineCurrent_diffusion]
  exact (lineCurrent_orbit p .spin).criterion (currentTests p hβ hf hU)

end Hubbard.Line
