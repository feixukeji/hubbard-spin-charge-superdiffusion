module

public import Hubbard.FiniteDynamics
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differentiating finite Gibbs correlations

This module keeps the finite-volume dynamics concrete. It packages the
continuous trace functional, differentiates the Gibbs functional, and records
the resulting derivative for Hubbard-chain current correlations and moments.
-/

@[expose] public section
noncomputable section

open NormedSpace
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator
namespace Hubbard
namespace Thermal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The trace, viewed as a real continuous linear map on complex matrices. -/
noncomputable def traceCLM : Matrix n n ℂ →L[ℝ] ℂ :=
  (Matrix.traceLinearMap n ℝ ℂ).toContinuousLinearMap

@[simp] lemma traceCLM_apply (X : Matrix n n ℂ) : traceCLM X = Matrix.trace X := by
  rfl

/-- Derivative of a matrix trace along a differentiable real path. -/
lemma hasDerivAt_trace (t : ℝ) {f : ℝ → Matrix n n ℂ} {f' : Matrix n n ℂ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => Matrix.trace (f s)) (Matrix.trace f') t := by
  have h := (traceCLM (n := n)).hasFDerivAt.comp_hasDerivAt t hf
  simpa [Function.comp_def] using h

/-- The derivative of the real-time conjugation path. -/
def evolveDerivative (t : ℝ) (K X : Matrix n n ℂ) : Matrix n n ℂ :=
  (NormedSpace.exp (t • (Complex.I • K)) * (Complex.I • K) * X) *
      NormedSpace.exp (t • (-Complex.I • K)) +
    (NormedSpace.exp (t • (Complex.I • K)) * X) *
      (NormedSpace.exp (t • (-Complex.I • K)) * (-Complex.I • K))

lemma hasDerivAt_evolveDerivative (t : ℝ) (K X : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => evolve s K X) (evolveDerivative t K X) t := by
  simpa only [evolveDerivative] using hasDerivAt_evolve_real t K X

/-- Derivative of a Gibbs expectation along a matrix-valued path. -/
lemma hasDerivAt_gibbs (t : ℝ) {f : ℝ → Matrix n n ℂ} {f' : Matrix n n ℂ}
    (hf : HasDerivAt f f' t) (β : ℝ) (K : Matrix n n ℂ) :
    HasDerivAt (fun s => gibbs β K (f s))
      (Matrix.trace (boltzmann β K * f') / partition β K) t := by
  have hm : HasDerivAt (fun s => boltzmann β K * f s)
      (boltzmann β K * f') t := hf.const_mul (boltzmann β K)
  have ht := hasDerivAt_trace t hm
  simpa [gibbs] using ht.div_const (partition β K)

/-- Derivative of a finite Gibbs correlation. -/
def corrDerivative (β t : ℝ) (K X Y : Matrix n n ℂ) : ℂ :=
  Matrix.trace (boltzmann β K * (X * evolveDerivative t K Y)) / partition β K

lemma hasDerivAt_corr (β : ℝ) (t : ℝ) (K X Y : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => corr β s K X Y)
      (corrDerivative β t K X Y) t := by
  have he := hasDerivAt_evolveDerivative t K Y
  have hxy := he.const_mul X
  have hg := hasDerivAt_gibbs t hxy β K
  simpa [corr, corrDerivative] using hg

lemma hasDerivAt_corr_re (β : ℝ) (t : ℝ) (K X Y : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => (corr β s K X Y).re)
      (corrDerivative β t K X Y).re t := by
  have hc := hasDerivAt_corr β t K X Y
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hc
  simpa [Function.comp_def] using hr

end Thermal

namespace Chain

open Fock Thermal

variable {L : ℕ}

/-- The finite-chain total-current trajectory in the Heisenberg picture. -/
def currentTrajectory (L : ℕ) (q : Channel) (U μ h t : ℝ) : Space L :=
  evolve t (H L U μ h) (J L q)

@[simp] lemma currentTrajectory_zero (L : ℕ) (q : Channel) (U μ h : ℝ) :
    currentTrajectory L q U μ h 0 = J L q := by
  simp [currentTrajectory, evolve_zero]

lemma currentTrajectory_add (L : ℕ) (q : Channel) (U μ h s t : ℝ) :
    currentTrajectory L q U μ h (s + t) =
      evolve s (H L U μ h) (currentTrajectory L q U μ h t) := by
  simp [currentTrajectory, evolve_add]

/-- The real finite-volume current correlation. -/
def currentCorrelation (L : ℕ) (q : Channel) (β U μ h t : ℝ) : ℝ :=
  (corr β t (H L U μ h) (J L q) (J L q)).re

lemma hasDerivAt_currentCorrelation (L : ℕ) (q : Channel) (β U μ h t : ℝ) :
    HasDerivAt (fun s : ℝ => currentCorrelation L q β U μ h s)
      (corrDerivative β t (H L U μ h) (J L q) (J L q)).re t := by
  simpa [currentCorrelation] using
    hasDerivAt_corr_re β t (H L U μ h) (J L q) (J L q)

/-- A finite-box real correlation is continuous in time. -/
lemma continuous_currentCorrelation (L : ℕ) (q : Channel) (β U μ h : ℝ) :
    Continuous (currentCorrelation L q β U μ h) := by
  exact continuous_iff_continuousAt.2 (fun t =>
    (hasDerivAt_currentCorrelation L q β U μ h t).continuousAt)

/-- The finite-chain spin and charge current correlations are Shiba images. -/
lemma currentCorrelation_shiba (L : ℕ) (β t U μ h : ℝ) :
    currentCorrelation L .spin β U μ h t =
      currentCorrelation L .charge β (-U) h μ t := by
  unfold currentCorrelation
  exact congrArg Complex.re (current_corr_shiba L β t U μ h)

/-- The finite-chain second moment is differentiable term by term. -/
lemma hasDerivAt_moment (z : Fin L) (q : Channel) (β t U μ h : ℝ) :
    HasDerivAt (fun s : ℝ => moment q z β s U μ h)
      (∑ x : Fin L, ((x.val : ℝ) - z.val)^2 *
        (corrDerivative β t (H L U μ h) (density annihilator q z)
          (density annihilator q x)).re) t := by
  unfold moment
  have hx (x : Fin L) : HasDerivAt
      (fun s : ℝ =>
        ((x.val : ℝ) - z.val)^2 *
          ((corr β s (H L U μ h) (density annihilator q z)
            (density annihilator q x)).re -
           (corr β 0 (H L U μ h) (density annihilator q z)
            (density annihilator q x)).re))
      (((x.val : ℝ) - z.val)^2 *
        (corrDerivative β t (H L U μ h) (density annihilator q z)
          (density annihilator q x)).re) t := by
    have hc := hasDerivAt_corr_re β t (H L U μ h)
      (density annihilator q z) (density annihilator q x)
    have hs := hc.sub_const (corr β 0 (H L U μ h)
      (density annihilator q z) (density annihilator q x)).re
    exact hs.const_mul _
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => hx x)
  simpa [sub_zero] using hs

end Chain
end Hubbard

