module

public import Hubbard.KMSStrip
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Real boundary uniqueness and integration of KMS strips

Exponentiating the difference gives a uniqueness principle for the
real part on a strip. For spectral superpositions, the Schwarz estimate
on interior disks gives a locally uniform bound on derivatives. Thus
no frequency moment assumption is needed to differentiate the integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter Topology

namespace Hubbard.Line

namespace KMSStrip
variable {β : ℝ} {lo hi lo' hi' : ℝ → ℂ} {f g : ℂ → ℂ}

theorem cexp (hf : KMSStrip β lo hi f) :
    KMSStrip β (Complex.exp ∘ lo) (Complex.exp ∘ hi) (Complex.exp ∘ f) where
  continuous := Complex.continuous_exp.comp_continuousOn hf.continuous
  holomorphic := Complex.differentiable_exp.comp_differentiableOn hf.holomorphic
  bounded := by
    obtain ⟨M, hm⟩ := hf.bounded
    refine ⟨Real.exp M, fun z hz => ?_⟩
    rw [Function.comp_apply, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hm z hz))
  lower t := by simp only [Function.comp_apply, hf.lower]
  upper t := by simp only [Function.comp_apply, hf.upper]

theorem re_nonpos (hf : KMSStrip β lo hi f) (hβ : 0 < β)
    (hl : ∀ t, (lo t).re ≤ 0) (hu : ∀ t, (hi t).re ≤ 0)
    {z : ℂ} (hz : z ∈ closedStrip β) : (f z).re ≤ 0 := by
  have hh := hf.cexp.norm_le hβ (C := 1)
    (fun t => by rw [Function.comp_apply, Complex.norm_exp, Real.exp_le_one_iff]; exact hl t)
    (fun t => by rw [Function.comp_apply, Complex.norm_exp, Real.exp_le_one_iff]; exact hu t) z hz
  rwa [Function.comp_apply, Complex.norm_exp, Real.exp_le_one_iff] at hh

/-- Both real boundary values determine the real part everywhere. -/
theorem re_eq (hf : KMSStrip β lo hi f) (hg : KMSStrip β lo' hi' g) (hβ : 0 < β)
    (hl : ∀ t, (lo t).re = (lo' t).re) (hu : ∀ t, (hi t).re = (hi' t).re)
    {z : ℂ} (hz : z ∈ closedStrip β) : (f z).re = (g z).re := by
  have h₁ := (hf.sub hg).re_nonpos hβ
    (fun t => by simp [hl]) (fun t => by simp [hu]) hz
  have h₂ := (hg.sub hf).re_nonpos hβ
    (fun t => by simp [hl]) (fun t => by simp [hu]) hz
  exact le_antisymm (sub_nonpos.mp h₁) (sub_nonpos.mp h₂)

end KMSStrip

/-- A uniformly bounded, continuously parametrized family of entire functions
can be integrated against a finite measure to produce a bounded KMS strip.
Only a bound on the closed strip is used. -/
theorem kmsStrip_integral (ν : Measure ℝ) [IsFiniteMeasure ν] {β C : ℝ}
    {F : ℝ → ℂ → ℂ} (hc : Continuous (Function.uncurry F))
    (hd : ∀ ω, Differentiable ℂ (F ω))
    (hb : ∀ ω, ∀ z ∈ closedStrip β, ‖F ω z‖ ≤ C) :
    KMSStrip β (fun t => ∫ ω, F ω t ∂ν)
      (fun t => ∫ ω, F ω (t + β * Complex.I) ∂ν) (fun z => ∫ ω, F ω z ∂ν) := by
  have hm (z : ℂ) : AEStronglyMeasurable (fun ω => F ω z) ν :=
    (hc.comp (continuous_id.prodMk (continuous_const (y := z)))).aestronglyMeasurable
  refine ⟨?_, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · exact continuousOn_of_dominated (F := fun z ω => F ω z) (fun z _ => hm z)
      (fun z hz => Eventually.of_forall fun ω => hb ω z hz)
      (integrable_const C) (Eventually.of_forall fun ω => (hd ω).continuous.continuousOn)
  · intro z hz
    have hnh : openStrip β ∈ 𝓝 z := (isOpen_Ioo.preimage Complex.continuous_im).mem_nhds hz
    obtain ⟨R, hr, hs⟩ := Metric.nhds_basis_ball.mem_iff.mp hnh
    have hsub : ball z R ⊆ closedStrip β :=
      hs.trans (Set.preimage_mono Set.Ioo_subset_Icc_self)
    have hh : 0 < R / 2 := by positivity
    have hmeas : AEStronglyMeasurable (fun ω => deriv (F ω) z) ν :=
      ((measurable_deriv_with_param hc).comp
        (measurable_id.prodMk (measurable_const (a := z)))).aestronglyMeasurable
    have hint : Integrable (fun ω => F ω z) ν := (integrable_const C).mono' (hm z)
      (Eventually.of_forall fun ω => hb ω z (hsub (mem_ball_self hr)))
    have hbound : ∀ᵐ ω ∂ν, ∀ w ∈ ball z (R/2), ‖deriv (F ω) w‖ ≤ (C+C)/(R/2) := by
      refine Eventually.of_forall fun ω w hw => ?_
      have hw' : ball w (R/2) ⊆ ball z R :=
        ball_subset_ball' (by linarith [mem_ball.mp hw])
      apply Complex.norm_deriv_le_div_of_mapsTo_ball (hd ω).differentiableOn _ hh
      intro x hx
      rw [mem_closedBall]
      exact (dist_le_norm_add_norm _ _).trans (add_le_add
        (hb ω x (hsub (hw' hx))) (hb ω w (hsub (hw' (mem_ball_self hh)))))
    have hh' := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w ω => F ω w) (F' := fun w ω => deriv (F ω) w)
      (ball_mem_nhds z hh) (Eventually.of_forall hm) hint hmeas hbound
      (integrable_const ((C+C)/(R/2)))
      (Eventually.of_forall fun ω w _ => (hd ω w).hasDerivAt)
    exact hh'.2.differentiableAt.differentiableWithinAt
  · exact ⟨C * ν.real Set.univ, fun z hz =>
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun ω => hb ω z hz)⟩

end Hubbard.Line

