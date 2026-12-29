module

public import Hubbard.RingCorrelation
public import Hubbard.FiniteDuhamel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Matrix Duhamel products on physical open and periodic chains

Local uniform convergence on complex disks permits an arbitrary fixed
imaginary-time integral. In particular the Duhamel product is independent
of how the ends were closed, along the sequence of all lengths.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line

variable (p : Model) (periodic : Bool) {X Y : Family}

theorem differentiable_lengthCorrelation (X Y : Family) (L : ℕ) :
    Differentiable ℂ (lengthCorrelation p periodic X Y L) := by
  let K := lengthH p periodic L
  let tr : Chain.Space L →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap _ ℂ ℂ).comp (LinearMap.mul ℂ _ (Thermal.boltzmann p.β K)))
  have h : Differentiable ℂ (fun w : ℂ => exp (w • K)) :=
    fun w => (hasDerivAt_exp_smul_const K w).differentiableAt
  have hg : Differentiable ℂ (fun z : ℂ => Complex.I * z) :=
    (differentiable_const Complex.I).mul differentiable_id
  have he : Differentiable ℂ (fun z : ℂ => exp (-((Complex.I * z) • K))) := by
    simpa only [Function.comp_def, Pi.neg_apply, neg_smul] using h.comp hg.neg
  have hc : Differentiable ℂ (fun z : ℂ => readAtLength Y L * (exp ((Complex.I*z) • K) *
      readAtLength X L * exp (-((Complex.I*z) • K)))) :=
    (differentiable_const _).mul (((h.comp hg).mul_const _).mul he)
  exact (tr.differentiable.comp hc).div_const (Thermal.partition p.β K)

def lengthDuhamel (X Y : Family) (t : ℝ) (L : ℕ) : ℂ :=
  let K := lengthH p periodic L
  Thermal.duhamel p.β K (Thermal.evolve t K (readAtLength X L)) (readAtLength Y L)

theorem lengthDuhamel_eq (X Y : Family) (t : ℝ) (L : ℕ) :
    lengthDuhamel p periodic X Y t L = (p.β : ℂ)⁻¹ *
      ∫ u in (0:ℝ)..p.β, lengthCorrelation p periodic X Y L (t + u * Complex.I) := by
  simp only [lengthDuhamel, Thermal.duhamel]
  apply congrArg ((p.β:ℂ)⁻¹ * ·)
  apply intervalIntegral.integral_congr
  intro u _
  have he : Complex.I * (t + u * Complex.I) = -(u : ℂ) + Complex.I * t := by
    rw [mul_add, mul_left_comm, Complex.I_mul_I, mul_neg_one, add_comm]
  let K := lengthH p periodic L
  have hc : Commute ((-(u:ℂ)) • K) ((Complex.I*t) • K) :=
    ((Commute.refl _).smul_left _).smul_right _
  simp only [lengthCorrelation, Thermal.imaginaryEvolve, Thermal.evolve, he, add_smul,
    neg_add_rev]
  rw [Matrix.exp_add_of_commute _ _ hc,
    Matrix.exp_add_of_commute _ _ hc.symm.neg_left.neg_right]
  simp only [K, neg_mul, neg_smul, neg_neg, mul_assoc]

theorem Local.lengthDuhamel_limit (hx : Local X) (hy : Local Y) (t : ℝ) :
    Tendsto (lengthDuhamel p periodic X Y t) atTop
      (𝓝 ((p.β : ℂ)⁻¹ * ∫ u in (0:ℝ)..p.β, correlation p X Y (t + u * Complex.I))) := by
  let g := fun u : ℝ => (t:ℂ) + u * Complex.I
  have hg : Continuous g := by unfold g; fun_prop
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (hx.lengthCorrelation_limit p periodic hy) _ ((isCompact_uIcc (a := 0) (b := p.β)).image hg)
  have hf : TendstoUniformlyOn (fun L u => lengthCorrelation p periodic X Y L (g u))
      (fun u => correlation p X Y (g u)) atTop (Set.uIcc 0 p.β) := by
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with L hL u hu
    exact hL _ ⟨u,hu,rfl⟩
  have hi := hf.tendsto_intervalIntegral_of_continuousOn (μ := volume)
    (Eventually.of_forall fun L =>
      ((differentiable_lengthCorrelation p periodic X Y L).continuous.comp hg).continuousOn)
  exact (hi.const_mul _).congr fun L => (lengthDuhamel_eq p periodic X Y t L).symm

end Hubbard.Line
