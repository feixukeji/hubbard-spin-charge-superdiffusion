module

public import Hubbard.KMSStrip
public import Hubbard.LineDynamics
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring

/-!
# Finite-box analytic correlations and KMS boundary values

The analytic variable is physical time. The convention for the complex
evolution in `Line.act` is therefore `I * z`. On the top boundary, the
Boltzmann weight cancels the imaginary-time conjugation by trace cyclicity.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

variable (p : Model) (X Y : Family)

/-- Correlation with the time-dependent observable on the right. -/
def boxCorrelation (n : ℕ) (z : ℂ) : ℂ := finite p (Y * act p (Complex.I * z) X) n

/-- Its thermodynamic-limit expression, used when the family converges. -/
def correlation (z : ℂ) : ℂ := omega p (Y * act p (Complex.I * z) X)

theorem differentiable_boxCorrelation (n : ℕ) :
    Differentiable ℂ (boxCorrelation p X Y n) := by
  let K := H p n (box n)
  let tr : Mat n →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap _ ℂ ℂ).comp (LinearMap.mul ℂ _ (Thermal.boltzmann p.β K)))
  have h : Differentiable ℂ (fun w : ℂ => exp (w • K)) :=
    fun w => (hasDerivAt_exp_smul_const K w).differentiableAt
  have hg : Differentiable ℂ (fun z : ℂ => Complex.I * z) :=
    (differentiable_const Complex.I).mul differentiable_id
  have he : Differentiable ℂ (fun z : ℂ => exp (-((Complex.I * z) • K))) := by
    simpa only [Function.comp_def, Pi.neg_apply, neg_smul] using h.comp hg.neg
  have hc : Differentiable ℂ (fun z : ℂ => Y n * (exp ((Complex.I*z) • K) * X n *
      exp (-((Complex.I*z) • K)))) :=
    (differentiable_const (Y n)).mul (((h.comp hg).mul_const _).mul he)
  exact (tr.differentiable.comp hc).div_const (Thermal.partition p.β K)

/-- Separating real time removes any growth along the unbounded direction. -/
theorem norm_act_horizontal (z : ℂ) (n : ℕ) :
    ‖act p (Complex.I * z) X n‖ = ‖act p (-(z.im : ℂ)) X n‖ := by
  have he : Complex.I * z = Complex.I * z.re + -(z.im : ℂ) := by
    conv => lhs; rw [← z.re_add_im]
    rw [mul_add, mul_left_comm, Complex.I_mul_I, mul_neg_one]
  rw [he, ← act_compose, norm_act_real]

theorem boxCorrelation_lower (n : ℕ) (t : ℝ) :
    boxCorrelation p X Y n t = finite p (Y * act p (Complex.I * t) X) n := rfl

theorem boxCorrelation_upper (n : ℕ) (t : ℝ) :
    boxCorrelation p X Y n (t + p.β * Complex.I) =
      finite p (act p (Complex.I * t) X * Y) n := by
  have he : Complex.I * (t + p.β * Complex.I) = -(p.β : ℂ) + Complex.I * t := by
    rw [mul_add, mul_left_comm, Complex.I_mul_I, mul_neg_one, add_comm]
  rw [boxCorrelation, he, ← act_compose]
  simp only [finite, expect, Pi.mul_apply, act, conj_imaginaryEvolve]
  exact (Thermal.gibbs_kms _ _ _ _).symm

theorem omega_kms_boundary (t : ℝ) :
    correlation p X Y (t + p.β * Complex.I) =
      omega p (act p (Complex.I * t) X * Y) := by
  unfold correlation omega
  exact congrArg (limUnder atTop) (funext fun n => boxCorrelation_upper p X Y n t)

theorem norm_boxCorrelation_le (n : ℕ) (z : ℂ) :
    ‖boxCorrelation p X Y n z‖ ≤ ‖Y n‖ * ‖act p (Complex.I * z) X n‖ :=
  (norm_expect_le p n (box n) _).trans (norm_mul_le _ _)

theorem boxCorrelation_strip (n : ℕ) :
    KMSStrip p.β (fun t => finite p (Y * act p (Complex.I * t) X) n)
      (fun t => finite p (act p (Complex.I * t) X * Y) n) (boxCorrelation p X Y n) where
  continuous := (differentiable_boxCorrelation p X Y n).continuous.continuousOn
  holomorphic := (differentiable_boxCorrelation p X Y n).differentiableOn
  bounded := by
    have h : Continuous (fun s : ℝ => act p (-(s : ℂ)) X n) :=
      (continuous_conj p n (box n) _).comp Complex.continuous_ofReal.neg
    obtain ⟨M, hm⟩ := isCompact_Icc (a := (0:ℝ)) (b := p.β)
      |>.exists_bound_of_continuousOn h.continuousOn
    refine ⟨‖Y n‖ * M, fun z hz => (norm_boxCorrelation_le p X Y n z).trans ?_⟩
    rw [norm_act_horizontal]
    exact mul_le_mul_of_nonneg_left (hm z.im hz) (norm_nonneg _)
  lower := boxCorrelation_lower p X Y n
  upper := boxCorrelation_upper p X Y n

/-- Uniform strip bound with no dependence on temperature or volume in
the constant. It is sharp for the identity observable. -/
theorem norm_boxCorrelation_strip (hβ : 0 < p.β) (n : ℕ) (z : ℂ)
    (hz : z ∈ closedStrip p.β) : ‖boxCorrelation p X Y n z‖ ≤ ‖Y n‖ * ‖X n‖ := by
  refine (boxCorrelation_strip p X Y n).norm_le hβ ?_ ?_ z hz
  · intro t
    simpa only [boxCorrelation, norm_act_real] using norm_boxCorrelation_le p X Y n t
  · intro t
    apply (norm_expect_le p n (box n) _).trans
    simp only [Pi.mul_apply]
    exact (norm_mul_le _ _).trans (by rw [norm_act_real, mul_comm])

end Hubbard.Line

