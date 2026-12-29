module

public import Hubbard.CurrentFlow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Time averages of microscopic densities

The average of a continuous trajectory belongs to the generator domain.
Its derivative is the endpoint increment divided by the averaging time.
Skew-adjointness against an integrated current is a consequence of the
isometric group law. No unbounded-operator extension is needed.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
namespace Hubbard.CurrentFlow

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {j : ℝ → V}
    (F : CurrentFlow j) {Y D : V} {T b : ℝ}

theorem move_current (Y : V) (s : ℝ) :
    inner ℝ Y (j s) = inner ℝ (F.U (-s) Y) (j 0) := by
  rw [← (F.U s).inner_map_map (F.U (-s) Y) (j 0), ← F.add, add_neg_cancel, F.zero,
    ← F.current]

theorem Generates.continuous {F : CurrentFlow j} (h : F.Generates Y D) :
    Continuous (fun t => F.U t Y) :=
  continuous_iff_continuousAt.mpr fun t => (h.at_time t).continuousAt

variable [CompleteSpace V]

theorem Generates.skew {F : CurrentFlow j} (h : F.Generates Y D) (s : ℝ) :
    inner ℝ Y (j s - j 0) = -inner ℝ D (integrated j s) := by
  have he : (∫ t in (0:ℝ)..s, F.U (-t) D) = -(F.U (-s) Y - Y) := by
    rw [intervalIntegral.integral_comp_neg (fun t => F.U t D), neg_zero,
      intervalIntegral.integral_symm, h.integral_eq]
  have hi : IntervalIntegrable (fun t => F.U (-t) D) volume 0 s := by
    simpa using (h.intervalIntegrable 0 (-s)).comp_sub_left 0
  have hv : inner ℝ (j 0) (∫ t in (0:ℝ)..s, F.U (-t) D) =
      inner ℝ D (integrated j s) := by
    rw [integrated, ← innerSL_apply_apply ℝ, ← innerSL_apply_apply ℝ,
      ← (innerSL ℝ (j 0)).intervalIntegral_comp_comm hi,
      ← (innerSL ℝ D).intervalIntegral_comp_comm (F.continuous.intervalIntegrable 0 s)]
    apply intervalIntegral.integral_congr
    intro t _
    change inner ℝ (j 0) (F.U (-t) D) = inner ℝ D (j t)
    rw [real_inner_comm, F.move_current D t]
  rw [he, inner_neg_right, real_inner_comm] at hv
  rw [inner_sub_right, F.move_current Y s, ← inner_sub_left, ← hv, neg_neg]

def average (T : ℝ) (Y : V) := T⁻¹ • integrated (fun s => F.U s Y) T
def endpoint (T : ℝ) (Y : V) := T⁻¹ • (F.U T Y - Y)

theorem average_generator (hc : Continuous (fun t => F.U t Y)) (T : ℝ) :
    F.Generates (F.average T Y) (F.endpoint T Y) := by
  let f := fun t => F.U t Y
  have hp (t : ℝ) : HasDerivAt (integrated f) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he (r : ℝ) : F.U r (integrated f T) = integrated f (r+T) - integrated f r := by
    rw [eq_sub_iff_add_eq, add_comm]
    unfold integrated
    rw [← (F.U r).intervalIntegral_comp_comm]
    have hmove (u : ℝ) : F.U r (f u) = f (r+u) := (F.add _ _ _).symm
    simp_rw [hmove]
    rw [intervalIntegral.integral_comp_add_left, add_zero]
    exact intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have hh := (((hp (0+T)).comp_add_const 0 T).sub (hp 0)).const_smul T⁻¹
  have hh₀ : f 0 = Y := F.zero Y
  rw [zero_add, hh₀] at hh
  change HasDerivAt (fun r => F.U r (T⁻¹ • integrated f T)) (T⁻¹ • (F.U T Y - Y)) 0
  simp_rw [map_smul, he]
  exact hh

omit [CompleteSpace V] in
theorem average_norm (ht : 0 < T) (Y : V) : ‖F.average T Y‖ ≤ ‖Y‖ := by
  rw [average, integrated, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  refine (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun s => F.U s Y)
      (fun s _ => ((F.U s).norm_map _).le)) (inv_pos.mpr ht).le).trans ?_
  rw [sub_zero, abs_of_pos ht, mul_comm ‖Y‖, inv_mul_cancel_left₀ ht.ne']

theorem average_overlap (ht : 0 < T) (hc : Continuous (fun t => F.U t Y))
    (hb : ∀ s ∈ Set.Icc 0 T, b ≤ inner ℝ (F.U s Y) (j 0)) :
    b ≤ inner ℝ (F.average T Y) (j 0) := by
  have h := intervalIntegral.integral_mono_on ht.le (intervalIntegrable_const (c := b))
    ((continuous_const.inner (𝕜 := ℝ) hc).intervalIntegrable 0 T (μ := volume))
    (fun s hs => (hb s hs).trans_eq (real_inner_comm _ _))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  rw [average, real_inner_smul_left, real_inner_comm, integrated, ← innerSL_apply_apply ℝ,
    ← (innerSL ℝ (j 0)).intervalIntegral_comp_comm (hc.intervalIntegrable _ _),
    le_inv_mul_iff₀ ht]
  exact h

theorem Generates.drift {F : CurrentFlow j} (h : F.Generates Y D)
    (s : ℝ) {B : ℝ} (hb : ∀ t ∈ Set.uIcc 0 s, |inner ℝ (F.U t D) (j 0)| ≤ B) :
    |inner ℝ (F.U s Y) (j 0) - inner ℝ Y (j 0)| ≤ B * |s| := by
  rw [← inner_sub_left, ← h.integral_eq, real_inner_comm, ← innerSL_apply_apply ℝ,
    ← (innerSL ℝ (j 0)).intervalIntegral_comp_comm (h.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := s) (f := fun t => innerSL ℝ (j 0) (F.U t D))
    (C := B) (fun t ht => by
      rw [Real.norm_eq_abs, innerSL_apply_apply, real_inner_comm]
      exact hb t (Set.uIoc_subset_uIcc ht))

end Hubbard.CurrentFlow
