module

public import Hubbard.LineRotationCovariant
public import Hubbard.LineModeContinuity

/-!
# Equality of the three time-integrated microscopic currents in norm

At every momentum and real time, isotropy identifies the physical
current correlation with the longitudinal one. Green--Kubo then
identifies the norms of their Hilbert-space integrals.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line
variable (p : Model) (hh : p.h = 0)
include hh

theorem state_currentAxis_mul_flow (a b : Axis) (x y : ℤ) (t : ℝ) :
    state p (currentAxis a x * flow p t (currentAxis b y)) =
      if a = b then state p (currentOp .spin x * flow p t (currentOp .spin y)) else 0 :=
  (covariant_currentAxis x).contract p hh ((covariant_currentAxis y).flow p hh t) a b

theorem momentumPair_currentAxis (a b : Axis) (k t : ℝ) :
    momentumPair p k (currentAxis a 0) (flow p t (currentAxis b 0)) =
      if a = b then momentumPair p k (currentOp .spin 0) (flow p t (currentOp .spin 0))
      else 0 := by
  change _ = if a = b then momentumPair p k (currentAxis .z 0)
    (flow p t (currentAxis .z 0)) else 0
  simp only [momentumPair, pairAt, chainCov, star_currentAxis, translate_flow,
    translate_currentAxis, zero_add, state_currentAxis, zero_mul, sub_zero,
    state_currentAxis_mul_flow p hh, ite_true]
  by_cases h : a = b <;> simp [h]

theorem inner_mode_currentAxis (a b : Axis) (k t : ℝ) :
    inner ℂ (vector p k (currentAxis_mem p a 0))
      (modeFlow p k t (vector p k (currentAxis_mem p b 0))) =
      if a = b then inner ℂ (currentMode p .spin k)
        (modeFlow p k t (currentMode p .spin k)) else 0 := by
  simp only [currentMode, modeFlow_vector, inner_vector]
  exact momentumPair_currentAxis p hh a b k t

theorem norm_vector_currentAxis (a : Axis) (k : ℝ) :
    ‖vector p k (currentAxis_mem p a 0)‖ = ‖currentMode p .spin k‖ := by
  have h := inner_mode_currentAxis p hh a a k 0
  rw [modeFlow_zero, modeFlow_zero, ite_eq_left rfl] at h
  have h' := congrArg (fun z : ℂ => RCLike.re z) h
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h'
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h'

theorem norm_integrated_currentAxis (a : Axis) (k t : ℝ) :
    ‖integrated (fun s => modeFlow p k s (vector p k (currentAxis_mem p a 0))) t‖ =
      ‖integrated (fun s => modeFlow p k s (currentMode p .spin k)) t‖ := by
  have hc :
      Hubbard.correlation (fun s => modeFlow p k s (vector p k (currentAxis_mem p a 0))) =
        Hubbard.correlation (fun s => modeFlow p k s (currentMode p .spin k)) := by
    funext s
    simp only [Hubbard.correlation, modeFlow_zero, real_inner_eq_re_inner ℂ,
      inner_mode_currentAxis p hh a a, ite_true]
  have h := (modeFlow_isOrbit p k (vector p k (currentAxis_mem p a 0))).green_kubo t
  rw [hc, ← (modeFlow_isOrbit p k (currentMode p .spin k)).green_kubo] at h
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

end Hubbard.Line
