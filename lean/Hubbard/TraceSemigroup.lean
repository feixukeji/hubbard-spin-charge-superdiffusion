module

public import Hubbard.TraceSemigroupMesh
public import Hubbard.TraceUniform

/-!
# Continuous-time semigroup law with the longitudinal endpoint

Approximate both durations by positive multiples of the same mesh size.
Continuity in measure of the solution gives a common subsequence with
almost sure convergence at the two durations and their sum. The marks
converge along that same subsequence for every sample.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceReplica
open TraceBrownian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)

theorem tendstoInMeasure_atTime {u : ℕ → ℝ} {t : ℝ} (hu : Tendsto u atTop (𝓝 t)) :
    TendstoInMeasure prob (fun n => atTime D V (u n)) atTop (atTime D V t) := by
  have hd : Tendsto (fun n => u n • D) atTop (𝓝 (t • D)) := hu.smul tendsto_const_nhds
  have hv : Tendsto (fun n a => Real.sqrt (u n) • V a) atTop (𝓝 (fun a => Real.sqrt t • V a)) :=
    tendsto_pi_nhds.mpr fun _ => hu.sqrt.smul tendsto_const_nhds
  exact tendstoInMeasure_solution hd hv

namespace TimeGrid

theorem joint_subsequence {u : ℕ → ℝ} {t : ℝ} (hu : Tendsto u atTop (𝓝 t)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ᵐ ω ∂prob,
      Tendsto (fun n => joint D V (u (a n)) ω) atTop (𝓝 (joint D V t ω)) := by
  obtain ⟨a, ha, he⟩ := (tendstoInMeasure_atTime D V hu).exists_seq_tendsto_ae
  refine ⟨a, ha, he.mono fun ω hω => ?_⟩
  exact hω.prodMk_nhds ((hu.sqrt.comp ha.tendsto_atTop).mul_const (TraceSystem.m ω))

theorem law_limit {u v : ℕ → ℝ} {s t : ℝ} (hu : Tendsto u atTop (𝓝 s))
    (hv : Tendsto v atTop (𝓝 t))
    (h : ∀ n, IdentDistrib (joint D V (u n + v n))
      (fun ω : Ω × Ω => join (joint D V (u n) ω.1, joint D V (v n) ω.2))
      prob (prob.prod prob)) :
    IdentDistrib (joint D V (s+t))
      (fun ω : Ω × Ω => join (joint D V s ω.1, joint D V t ω.2)) prob (prob.prod prob) := by
  obtain ⟨a, ha, hsum⟩ := joint_subsequence D V (hu.add hv)
  obtain ⟨b, hb, hl⟩ := joint_subsequence D V (hu.comp ha.tendsto_atTop)
  obtain ⟨c, hc, hr⟩ := joint_subsequence D V
    ((hv.comp ha.tendsto_atTop).comp hb.tendsto_atTop)
  refine TraceSystem.Split.identDistrib_of_ae_limits (fun n => h (a (b (c n))))
    (by fun_prop) (by fun_prop) ?_ ?_
  · exact hsum.mono fun _ hω => (hω.comp hb.tendsto_atTop).comp hc.tendsto_atTop
  · filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := prob)).ae hl,
      (Measure.quasiMeasurePreserving_snd (μ := prob)).ae hr] with ω h₁ h₂
    exact (continuous_join.tendsto _).comp ((h₁.comp hc.tendsto_atTop).prodMk_nhds h₂)

private def count (t : ℝ) (n : ℕ) := ⌊t * ((n+1 : ℕ) : ℝ)⌋₊ + 1

private def duration (t : ℝ) (n : ℕ) := (count t n : ℝ) * ((n+1 : ℕ) : ℝ)⁻¹

private theorem duration_limit {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (duration t) atTop (𝓝 t) := by
  have hn : Tendsto (fun n : ℕ => ((n+1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  simpa +unfoldPartialApp only [duration, count, Function.comp_def, Nat.cast_succ,
    add_mul, one_mul, div_eq_mul_inv, add_zero] using
    ((tendsto_nat_floor_mul_div_atTop ht).comp hn).add (tendsto_inv_atTop_zero.comp hn)

end TimeGrid

/-- The joint law at the sum of two nonnegative times is obtained from
two independent samples, multiplying first the `s` factor, then the `t`
factor and adding the corresponding marks. -/
theorem semigroup_law {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IdentDistrib (fun ω => (atTime D V (s+t) ω, markTime (s+t) ω))
      (fun ω : Ω × Ω =>
        (atTime D V s ω.1 * atTime D V t ω.2, markTime s ω.1 + markTime t ω.2))
      prob (prob.prod prob) := by
  refine TimeGrid.law_limit D V (TimeGrid.duration_limit hs) (TimeGrid.duration_limit ht) ?_
  intro n
  exact TimeGrid.law_multiples D V (by positivity : 0 ≤ ((n+1 : ℕ) : ℝ)⁻¹)
    (show 1 ≤ TimeGrid.count s n by unfold TimeGrid.count; omega)
    (show 1 ≤ TimeGrid.count t n by unfold TimeGrid.count; omega)

end Hubbard.TraceReplica
