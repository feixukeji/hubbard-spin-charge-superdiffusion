module

public import Hubbard.Powers
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrated currents and the current test (Sections 2.4 and 4.3)

We work in the real Hilbert space for the symmetrised product. The orbital
hypothesis only records isometric translations of a single current trajectory.
-/

@[expose] public section

noncomputable section

open Filter Topology MeasureTheory
namespace Hubbard

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Real-time translates of the total current per site. -/
structure Orbit (j : ℝ → V) : Prop where
  continuous : Continuous j
  shift : ∀ s, ∃ U : V →ₗᵢ[ℝ] V, ∀ t, j (s + t) = U (j t)

def integrated (j : ℝ → V) (t : ℝ) : V := ∫ s in (0:ℝ)..t, j s

/-- Green–Kubo norm convention, with the quotient set to zero at zero. -/
def diffusion (j : ℝ → V) (t : ℝ) : ℝ := ‖integrated j t‖ ^ 2 / t

variable {j : ℝ → V}

@[simp] lemma integrated_zero : integrated j 0 = 0 := by simp [integrated]
@[simp] lemma diffusion_zero : diffusion j 0 = 0 := by simp [diffusion]

theorem tD_diffusion (j : ℝ → V) (t : ℝ) : tD (diffusion j) t = ‖integrated j t‖ ^ 2 := by
  by_cases ht : t = 0
  · simp [ht, tD]
  · unfold tD diffusion
    field_simp

namespace Orbit

lemma norm_const (h : Orbit j) (t : ℝ) : ‖j t‖ = ‖j 0‖ := by
  obtain ⟨U, hU⟩ := h.shift t
  simpa only [add_zero, U.norm_map] using congrArg norm (hU 0)

lemma integrated_bound (h : Orbit j) (t : ℝ) : ‖integrated j t‖ ≤ ‖j 0‖ * |t| := by
  simpa only [integrated, sub_zero] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (f := j)
      (fun s _ => (h.norm_const s).le))

lemma continuous_diffusion (h : Orbit j) : Continuous (diffusion j) := by
  have hc : Continuous (integrated j) :=
    intervalIntegral.continuous_primitive (fun a b => h.continuous.intervalIntegrable a b) 0
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst t
    rw [ContinuousAt, diffusion_zero, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (g := fun s => ‖j 0‖ ^ 2 * |s|) ?_ ?_
    · intro s
      by_cases hs : s = 0
      · simp [hs]
      have hb := pow_le_pow_left₀ (norm_nonneg _) (h.integrated_bound s) 2
      rw [mul_pow] at hb
      simp only [diffusion, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖integrated j s‖)]
      rw [div_le_iff₀ (abs_pos.mpr hs)]
      linarith
    · have h0 : Continuous (fun s : ℝ => ‖j 0‖ ^ 2 * |s|) := continuous_const.mul continuous_id.abs
      simpa only [abs_zero, mul_zero] using h0.tendsto 0
  · exact (hc.norm.pow 2).continuousAt.div continuousAt_id ht

variable [CompleteSpace V]

/-- Norm of a stationary increment. -/
theorem increment (h : Orbit j) (s t : ℝ) :
    ‖integrated j (s + t) - integrated j s‖ = ‖integrated j t‖ := by
  obtain ⟨U, hU⟩ := h.shift s
  have eq : integrated j s + U (integrated j t) = integrated j (s + t) := by
    unfold integrated
    rw [← U.intervalIntegral_comp_comm]
    simp_rw [← hU]
    rw [intervalIntegral.integral_comp_add_left, add_zero]
    exact intervalIntegral.integral_add_adjacent_intervals
      (h.continuous.intervalIntegrable _ _) (h.continuous.intervalIntegrable _ _)
  rw [← eq, add_sub_cancel_left, U.norm_map]

theorem motion (h : Orbit j) : Motion (diffusion j) := by
  refine ⟨h.continuous_diffusion, diffusion_zero, fun _ ht => div_nonneg (sq_nonneg _) ht,
    ⟨‖j 0‖ ^ 2, sq_nonneg _, ?_⟩, ?_, ?_⟩
  · intro t ht
    rw [tD_diffusion, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [abs_of_nonneg ht] using h.integrated_bound t) 2
  · intro s t _ _
    simp only [tD_diffusion, Real.sqrt_sq (norm_nonneg _)]
    rw [← h.increment s t, add_comm ‖integrated j s‖]
    exact norm_le_norm_sub_add _ _
  · intro s t _ _
    simp only [tD_diffusion, Real.sqrt_sq (norm_nonneg _)]
    rw [← h.increment s t]
    exact norm_le_norm_add_norm_sub _ _

end Orbit

/-- Microscopic inputs to the current test in Section 4.3. The sign of the
interaction is absorbed in Y, G and F. The first family is the direct
short-time test at scale proportional to T. The second is the averaged
charge G and its derivative F, with the skew-adjointness identity. -/
def CurrentTests (j : ℝ → V) : Prop :=
  ∃ b > (0:ℝ), ∃ C > (0:ℝ), ∃ R₀ > (0:ℝ),
    (∀ᶠ T in atTop, ∃ Y : V, ‖Y‖ ≤ C * Real.sqrt T ∧
      ∀ s ∈ Set.Icc 0 T, b ≤ inner ℝ Y (j s)) ∧
    ∀ R, R₀ ≤ R → ∃ G F : V, ‖G‖ ≤ C * Real.sqrt R ∧ 2 * b ≤ inner ℝ G (j 0) ∧
      ‖F‖ * Real.sqrt (R ^ 3) ≤ C * Real.sqrt (Estar (diffusion j) R) ∧
      ∀ s, 0 ≤ s → inner ℝ G (j s - j 0) = -inner ℝ F (integrated j s)

variable [CompleteSpace V]

omit [CompleteSpace V] in
private lemma inner_upper (u v : V) : inner ℝ u v ≤ ‖u‖ * ‖v‖ := by
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

/-- Integrating the signed overlap and applying Cauchy–Schwarz. -/
theorem Orbit.test_bound (h : Orbit j) {b C R T : ℝ} (hb : 0 < b) (hC : 0 < C)
    (hR : 0 ≤ R) (hT : 0 ≤ T) {G : V} (hG : ‖G‖ ≤ C * Real.sqrt R)
    (ho : ∀ s ∈ Set.Icc 0 T, b ≤ inner ℝ G (j s)) :
    (b / C) ^ 2 * T ^ 2 ≤ R * tD (diffusion j) T := by
  have hm := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := T)
    (f := fun _ => b) (g := fun s => innerSL ℝ G (j s)) hT (by simp)
    (((innerSL ℝ G).continuous.comp h.continuous).intervalIntegrable _ _) ho
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    (innerSL ℝ G).intervalIntegral_comp_comm (h.continuous.intervalIntegrable 0 T),
    innerSL_apply_apply] at hm
  have hv : T * b ≤ C * Real.sqrt R * ‖integrated j T‖ :=
    hm.trans ((inner_upper G (integrated j T)).trans
      (mul_le_mul_of_nonneg_right hG (norm_nonneg _)))
  have hs := pow_le_pow_left₀ (mul_nonneg hT hb.le) hv 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hR] at hs
  rw [tD_diffusion, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- The criterion and linear lower bound of Section 4.3, with both constants
equal to `(b / C)²`. -/
theorem Orbit.criterion (h : Orbit j) (tests : CurrentTests j) : Criterion (diffusion j) := by
  obtain ⟨b, hb, C, hC, R₀, hR₀, hdirect, htest⟩ := tests
  refine ⟨h.motion, (b/C)^2, by positivity, (b/C)^2, by positivity, R₀, hR₀, ?_⟩
  filter_upwards [hdirect, eventually_gt_atTop (0:ℝ)] with T hY hT
  constructor
  · obtain ⟨Y, hY, hy⟩ := hY
    have hp := h.test_bound hb hC hT.le hT.le hY hy
    unfold tD at hp
    apply le_of_mul_le_mul_right _ (pow_pos hT 2)
    linarith
  intro R hR hscale
  have hRpos := hR₀.trans_le hR
  obtain ⟨G, F, hG, h0, hF, hskew⟩ := htest R hR
  refine h.test_bound hb hC hRpos.le hT.le hG ?_
  intro s hs
  have hER := h.motion.Estar_nonneg hRpos.le
  have hET := h.motion.Estar_nonneg hT.le
  have hsT : ‖integrated j s‖ ≤ Real.sqrt (Estar (diffusion j) T) := by
    have hm := h.motion.le_Estar hs.1 hs.2
    rwa [tD_diffusion, ← Real.sqrt_le_sqrt_iff hET, Real.sqrt_sq (norm_nonneg _)] at hm
  have hp : Real.sqrt (Estar (diffusion j) R) * Real.sqrt (Estar (diffusion j) T) ≤
      b / C * Real.sqrt (R ^ 3) := by
    have hsqrt := Real.sqrt_le_sqrt hscale
    rwa [Real.sqrt_mul hER, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (div_pos hb hC).le] at hsqrt
  have herr : inner ℝ F (integrated j s) ≤ b := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr (pow_pos hRpos 3))
    calc
      _ ≤ (‖F‖ * ‖integrated j s‖) * Real.sqrt (R ^ 3) :=
        mul_le_mul_of_nonneg_right (inner_upper ..) (Real.sqrt_nonneg _)
      _ = (‖F‖ * Real.sqrt (R ^ 3)) * ‖integrated j s‖ := by ring
      _ ≤ (C * Real.sqrt (Estar (diffusion j) R)) * Real.sqrt (Estar (diffusion j) T) :=
        mul_le_mul hF hsT (norm_nonneg _) (by positivity)
      _ = C * (Real.sqrt (Estar (diffusion j) R) * Real.sqrt (Estar (diffusion j) T)) :=
        mul_assoc ..
      _ ≤ C * (b / C * Real.sqrt (R ^ 3)) := mul_le_mul_of_nonneg_left hp hC.le
      _ = _ := by field_simp
  have hshift := hskew s hs.1
  rw [inner_sub_right] at hshift
  linarith

end Hubbard
