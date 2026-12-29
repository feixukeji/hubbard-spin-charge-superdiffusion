module

public import Hubbard.LineContinuity

/-!
# The infinite-volume density-current Ward identity

Time invariance moves a derivative to the first density with a minus sign.
Applying the local continuity equation at both insertions and translating
the resulting currents gives the discrete Laplacian. Taking the real part
only at the end preserves the complex identity.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace Hubbard.Line
variable (p : Model) (q : Channel) (x : ℤ)

/-- Moving the Heisenberg evolution from one insertion to the other reverses time. -/
theorem state_move_flow (t : ℝ) (A B : ChainAlg) :
    state p (A * flow p t B) = state p (flow p (-t) A * B) := by
  rw [← state_invariant p (-t) (A * flow p t B), map_mul, ← flow_add, neg_add_cancel, flow_zero]

theorem state_hasDerivAt {F : ℝ → ChainAlg} {D : ChainAlg} {t : ℝ}
    (h : HasDerivAt F D t) : HasDerivAt (fun u => state p (F u)) (state p D) t :=
  ((state p).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

theorem lineCorr_first (t : ℝ) :
    HasDerivAt (lineCorr p q x)
      (state p (densityOp q 0 * flow p t (currentOp q (x-1) - currentOp q x))) t := by
  rw [show lineCorr p q x =
    fun s => state p (densityOp q 0 * flow p s (densityOp q x)) from funext (lineCorr_op p q x)]
  exact state_hasDerivAt p ((densityOp_hasDerivAt p q x t).const_mul _)

theorem currentCorr_first (t : ℝ) :
    HasDerivAt (currentCorr p q x)
      (state p (currentOp q 0 *
        (Complex.I • flow p t (ofQuasi ((currentAt_local q x).delta_local p).quasi)))) t :=
  state_hasDerivAt p ((currentOp_hasDerivAt p q x t).const_mul _)

theorem lineCorr_first_left (t : ℝ) :
    deriv (lineCorr p q x) t =
      state p (flow p (-t) (densityOp q 0) * (currentOp q (x-1) - currentOp q x)) := by
  rw [(lineCorr_first p q x t).deriv, state_move_flow]

theorem lineCorr_second (t : ℝ) :
    HasDerivAt (deriv (lineCorr p q x))
      (currentCorr p q (x-1) t + currentCorr p q (x+1) t - 2 * currentCorr p q x t) t := by
  have hd : HasDerivAt (fun s : ℝ => flow p (-s) (densityOp q 0))
      (-(flow p (-t) (currentOp q (0-1) - currentOp q 0))) t := by
    simpa only [Function.comp_def, neg_smul, one_smul] using
      (densityOp_hasDerivAt p q 0 (-t)).scomp t (hasDerivAt_id' t).neg
  rw [show deriv (lineCorr p q x) = _ from funext (lineCorr_first_left p q x)]
  refine (state_hasDerivAt p (hd.mul_const (currentOp q (x-1) - currentOp q x))).congr_deriv ?_
  rw [neg_mul, map_neg, ← state_move_flow, map_sub, mul_sub, sub_mul, sub_mul]
  simp only [map_sub, currentCorr_sub]
  rw [show x-1-(0-1) = x by omega, show x-(0-1) = x+1 by omega, sub_zero, sub_zero]
  ring

theorem lineCorr_re_deriv (t : ℝ) :
    HasDerivAt (fun s => (lineCorr p q x s).re) (deriv (lineCorr p q x) t).re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (lineCorr_first p q x t).differentiableAt.hasDerivAt

theorem lineCorr_re_second (t : ℝ) :
    HasDerivAt (deriv (fun s => (lineCorr p q x s).re))
      ((currentCorr p q (x-1) t).re + (currentCorr p q (x+1) t).re -
        2 * (currentCorr p q x t).re) t := by
  rw [show deriv (fun s => (lineCorr p q x s).re) =
    fun t => (deriv (lineCorr p q x) t).re from funext fun t => (lineCorr_re_deriv p q x t).deriv]
  simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (lineCorr_second p q x t)

/-- Simultaneous inversion of space and time conjugates the correlation. -/
theorem lineCorr_neg_space (t : ℝ) :
    lineCorr p q (-x) t = star (lineCorr p q x (-t)) := by
  rw [lineCorr_op p q x, ← state_star, star_mul, ← map_star, star_densityOp,
    star_densityOp, ← state_move_flow, lineCorr_sub, zero_sub]

theorem currentCorr_neg_space (t : ℝ) :
    currentCorr p q (-x) t = star (currentCorr p q x (-t)) := by
  change _ = star (state p (currentOp q 0 * flow p (-t) (currentOp q x)))
  rw [← state_star, star_mul, ← map_star, star_currentOp,
    star_currentOp, ← state_move_flow, currentCorr_sub, zero_sub]

theorem lineCorr_re_neg_space (t : ℝ) :
    (lineCorr p q (-x) t).re = (lineCorr p q x (-t)).re := by
  rw [lineCorr_neg_space, Complex.star_def, Complex.conj_re]

theorem currentCorr_re_neg_space (t : ℝ) :
    (currentCorr p q (-x) t).re = (currentCorr p q x (-t)).re := by
  rw [currentCorr_neg_space, Complex.star_def, Complex.conj_re]

theorem lineCorr_re_deriv_neg_space (t : ℝ) :
    deriv (fun s => (lineCorr p q (-x) s).re) t =
      -deriv (fun s => (lineCorr p q x s).re) (-t) := by
  rw [show (fun s => (lineCorr p q (-x) s).re) =
    (fun s => (lineCorr p q x (-s)).re) from funext (lineCorr_re_neg_space p q x)]
  have h := (lineCorr_re_deriv p q x (-t)).differentiableAt.hasDerivAt
  simpa only [Function.comp_def, neg_smul, one_smul] using
    (h.scomp t (hasDerivAt_id' t).neg).deriv

theorem lineCorr_re_deriv_odd :
    deriv (fun t => (lineCorr p q (-x) t).re) 0 =
      -deriv (fun t => (lineCorr p q x t).re) 0 := by
  simpa using lineCorr_re_deriv_neg_space p q x 0

end Hubbard.Line
