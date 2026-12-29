module

public import Hubbard.LineLiebRobinsonMomentum
public import Hubbard.LineModeEntire

/-!
# Local truncation of integrated spin and charge currents

The approximation is the integral of the same finite-interval orbit
in the operator algebra and at each momentum. The bound holds for
either time orientation.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open CARTrace

theorem currentOp_mem (q : Channel) (x : ℤ) :
    currentOp q x ∈ alg annihilate (Set.Icc x (x+1)) := by
  let n := x.natAbs + 1
  have hx : x ∈ box n := by rw [mem_box]; unfold n; omega
  have hy : x+1 ∈ box n := by rw [mem_box]; unfold n; omega
  rw [currentOp, ← (currentAt_localAt q x hx hy).boxEmbed_eq le_rfl]
  exact boxEmbed_mem_alg (currentAt_mem q x hx hy (by simp) (by simp))

theorem densityOp_mem (q : Channel) (x : ℤ) :
    densityOp q x ∈ alg annihilate (Set.Icc x x) := by
  obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop x.natAbs).and
    (densityAt_local q x).boxEmbed_eventually).exists
  rw [densityOp, ← he]
  exact boxEmbed_mem_alg (dens_mem q (box_mono hn (mem_box_natAbs x)) (by simp))

namespace LR
variable (p : Model) {a b : ℤ} {A : ChainAlg}

theorem continuous_internal (a b : ℤ) (A : ChainAlg) :
    Continuous (fun t => internal p a b t A) := by
  let _ : NormedAlgebra ℚ ChainAlg := .restrictScalars ℚ ℂ _
  have he (z : ℂ) : Continuous (fun t : ℝ => exp ((z * (t : ℂ)) • segmentH p a b)) :=
    exp_continuous.comp ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const)
  exact ((he _).mul continuous_const).mul (he _)

theorem continuous_internal_vector (k : ℝ) (ha : A ∈ alg annihilate (Set.Icc a b)) :
    Continuous (fun t => vector p k (alg_mem_span p (internal_mem p ha t))) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp ((continuous_internal p a b A).tendsto t)
  have hb := ht.const_mul (Real.sqrt (momentumBound p * ((b-a).natAbs+1 : ℝ)))
  rw [mul_zero] at hb
  refine squeeze_zero (fun _ => norm_nonneg _) (fun s => ?_) hb
  rw [← vector_sub]
  exact norm_vector_le p k (sub_mem (internal_mem p ha s) (internal_mem p ha t))

private theorem interval_le {s t : ℝ} (h : s ∈ Set.uIoc 0 t) : |s| ≤ |t| := by
  rcases Set.mem_uIoc.mp h with h|h
  · rw [abs_of_nonneg h.1.le, abs_of_nonneg (h.1.le.trans h.2)]
    exact h.2
  · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.le.trans h.2)]
    exact neg_le_neg h.1.le

private theorem exp_interval {s t : ℝ} (h : s ∈ Set.uIoc 0 t) (r : ℕ) :
    Real.exp (8 * Real.exp 1 * |s| - (r+1 : ℝ)) ≤
      Real.exp (8 * Real.exp 1 * |t| - (r+1 : ℝ)) :=
  by
    have hh := interval_le h
    gcongr

theorem integrated_internal (hab : a ≤ b) (ha : A ∈ alg annihilate (Set.Icc a b))
    (r : ℕ) (t : ℝ) :
    ‖(∫ s in (0:ℝ)..t, flow p s A) - (∫ s in (0:ℝ)..t, internal p (a-r) (b+r) s A)‖ ≤
      ‖A‖ * Real.exp (8 * Real.exp 1 * |t| - (r+1 : ℝ)) * |t| := by
  rw [← intervalIntegral.integral_sub ((continuous_flow p A).intervalIntegrable _ _)
    ((continuous_internal p _ _ A).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s hs => (lieb_robinson p hab ha r s).trans
      (mul_le_mul_of_nonneg_left (exp_interval hs r) (norm_nonneg _)))).trans ?_
  rw [sub_zero]

theorem integrated_mode (k : ℝ) (hab : a ≤ b) (ha : A ∈ alg annihilate (Set.Icc a b))
    (r : ℕ) (t : ℝ) :
    ‖integrated (fun s => modeFlow p k s (vector p k (alg_mem_span p ha))) t -
      integrated (fun s => vector p k (alg_mem_span p
        (internal_mem p (expanded_mem (r := r) ha) s))) t‖ ≤
      cost p ((b+r)-(a-r)).natAbs *
        (‖A‖ * Real.exp (8 * Real.exp 1 * |t| - (r+1 : ℝ))) * |t| := by
  rw [integrated, integrated, ← intervalIntegral.integral_sub
    ((continuous_modeFlow p k _).intervalIntegrable _ _)
    ((continuous_internal_vector p k (expanded_mem ha)).intervalIntegrable _ _)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (fun s hs => (mode_lieb_robinson p k hab ha r s).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_interval hs r)
        (norm_nonneg _)) (Real.sqrt_nonneg _)))).trans ?_
  rw [sub_zero]

/-- Physical two-site current in either channel. -/
theorem integrated_current_mode (k : ℝ) (q : Channel) (x : ℤ) (r : ℕ) (t : ℝ) :
    ‖integrated (fun s => modeFlow p k s (vector p k
      (local_mem_span p (currentAt_local q x)))) t -
      integrated (fun s => vector p k (alg_mem_span p
        (internal_mem p (expanded_mem (r := r) (currentOp_mem q x)) s))) t‖ ≤
      cost p (2*r+1) * (2 * Real.exp (8 * Real.exp 1 * |t| - (r+1 : ℝ))) * |t| := by
  have h := integrated_mode p k (by omega) (currentOp_mem q x) r t
  rw [show ((x+1+r)-(x-r)).natAbs = 2*r+1 by omega] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (norm_currentOp q x)
      (Real.exp_pos _).le) (Real.sqrt_nonneg _)) (abs_nonneg _))

end LR

end Hubbard.Line
