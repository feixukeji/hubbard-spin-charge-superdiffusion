module

public import Hubbard.TraceSplitLawEuler
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Joint splitting at the dyadic Euler limit

Both sides converge almost surely on their own probability spaces. The
finite laws agree at every refinement, so uniqueness of the weak limit
identifies the laws of the two limiting pairs.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica

namespace Split

theorem identDistrib_of_ae_limits {α β S : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace S] [TopologicalSpace S] [BorelSpace S] [HasOuterApproxClosed S]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {U : ℕ → α → S} {V : ℕ → β → S} {u : α → S} {v : β → S}
    (h : ∀ n, IdentDistrib (U n) (V n) μ ν)
    (hu : AEMeasurable u μ) (hv : AEMeasurable v ν)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => U n x) atTop (𝓝 (u x)))
    (hr : ∀ᵐ y ∂ν, Tendsto (fun n => V n y) atTop (𝓝 (v y))) :
    IdentDistrib u v μ ν := by
  have hl' := tendstoInDistribution_of_ae_tendsto (fun n => (h n).aemeasurable_fst) hu hl
  have hr' := tendstoInDistribution_of_ae_tendsto (fun n => (h n).aemeasurable_snd) hv hr
  refine ⟨hu, hv, tendstoInDistribution_unique U hl' ?_⟩
  refine ⟨hl'.forall_aemeasurable, hv, ?_⟩
  exact hr'.tendsto.congr fun n => Subtype.ext (h n).map_eq.symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (A : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ) (a : Fin 3)

def jointSolution (ω : Ω) := (solution A V ω, W a 1 ω)

@[fun_prop] theorem measurable_jointSolution : Measurable (jointSolution A V a) :=
  (measurable_solution A V).prodMk (measurable_W a 1)

variable [Nonempty ι]

theorem ae_tendsto_jointEuler : ∀ᵐ ω ∂prob,
    Tendsto (fun n : ℕ => jointEuler A V a (2^n) ω) atTop (𝓝 (jointSolution A V a ω)) := by
  filter_upwards [ae_tendsto_solution A V, B_zero_ae a, W_ae_eq_B a 1] with ω hω h₀ h₁
  have ht : Tendsto (fun n : ℕ => E A V (2^n) ω) atTop (𝓝 (solution A V ω)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hω i j
  have hs (n : ℕ) : ∑ i, inc (2^n) i ω a = W a 1 ω := by
    rw [sum_inc _ (by positivity), h₀, sub_zero, h₁]
  simp only [jointEuler, jointSolution, hs]
  exact ht.prodMk_nhds tendsto_const_nhds

/-- The same splitting works for any finite matrix system and any one
of the three endpoint coordinates. -/
theorem solution_law :
    IdentDistrib (jointSolution A V a)
      (fun ω : Ω × Ω =>
        join (jointSolution (halfDrift A) (halfNoise V) a ω.1,
              jointSolution (halfDrift A) (halfNoise V) a ω.2)) prob (prob.prod prob) := by
  refine identDistrib_of_ae_limits (fun n => euler_law A V a (2^n))
    (measurable_jointSolution A V a).aemeasurable (by fun_prop) ?_ ?_
  · filter_upwards [ae_tendsto_jointEuler A V a] with ω h
    simpa only [Function.comp_def, pow_succ, mul_two] using h.comp (tendsto_add_atTop_nat 1)
  · have h := ae_tendsto_jointEuler (halfDrift A) (halfNoise V) a
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := prob)).ae h,
      (Measure.quasiMeasurePreserving_snd (μ := prob)).ae h] with ω h₁ h₂
    exact (continuous_join.tendsto _).comp (h₁.prodMk_nhds h₂)

end Split

/-- Joint spectral law, retaining an arbitrary real drift parameter. -/
theorem split_law_drift (z : ℂ) (ξ : ℝ) :
    IdentDistrib (fun ω => (G z ξ ω, m ω))
      (fun ω : Ω × Ω =>
        (G (z / (Real.sqrt 2 : ℂ)) ξ ω.1 * G (z / (Real.sqrt 2 : ℂ)) ξ ω.2,
          (m ω.1 + m ω.2) / Real.sqrt 2)) prob (prob.prod prob) := by
  have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hd : Split.halfDrift (spectralD z ξ) = spectralD (z / (Real.sqrt 2 : ℂ)) ξ := by
    rw [Split.halfDrift, spectralD, spectralD, smul_smul, div_pow, hs, div_eq_inv_mul]
  have hv : Split.halfNoise (spectralV z) = spectralV (z / (Real.sqrt 2 : ℂ)) := by
    funext i
    rw [Split.halfNoise, spectralV, spectralV, smul_smul, div_eq_inv_mul]
  have h := Split.solution_law (spectralD z ξ) (spectralV z) 2
  rw [hd, hv] at h
  exact h

theorem split_law (z : ℂ) :
    IdentDistrib (fun ω => (G z 0 ω, m ω))
      (fun ω : Ω × Ω =>
        (G (z / (Real.sqrt 2 : ℂ)) 0 ω.1 * G (z / (Real.sqrt 2 : ℂ)) 0 ω.2,
          (m ω.1 + m ω.2) / Real.sqrt 2)) prob (prob.prod prob) :=
  split_law_drift z 0

end Hubbard.TraceSystem
