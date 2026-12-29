module

public import Hubbard.LineDuhamel
public import Hubbard.LineCutIncrement
public import Hubbard.LineSusceptibility
public import Hubbard.LineShibaCurrent

/-!
# The triangular time window for the infinite Hubbard chain

The Duhamel primitive has an exact Cesàro identity. The comparison
with the second moment is one-sided and its constant is independent
of time. The dyadic average lower bound alone rules out a finite limit
of the unweighted primitive.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Topology
namespace Hubbard.Line

variable (p : Model) (q : Channel) {T : ℝ}

/-- Integral without a time window of the infinite-chain Duhamel correlation. -/
def unweightedDuhamel (T : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..T, totalDuhamel p q t

/-- The finite-time Einstein ratio with a triangular window. -/
def triangularRatio (T : ℝ) : ℝ :=
  1 / susceptibility p q * ∫ t in (0:ℝ)..T, (1 - t/T) * totalDuhamel p q t

def triangularConstant : ℝ := p.β^2 * totalCorr p q 0 / (2 * susceptibility p q)

theorem continuous_totalDuhamel (hβ : 0 < p.β) : Continuous (totalDuhamel p q) := by
  let _ := (currentBochner p q).finite
  rw [totalDuhamel_eq p q hβ]
  exact continuous_cosineCorrelation _

theorem continuous_unweightedDuhamel (hβ : 0 < p.β) : Continuous (unweightedDuhamel p q) := by
  have hc := continuous_totalDuhamel p q hβ
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt

theorem triangular_eq_dbl (hβ : 0 < p.β) (T : ℝ) :
    triangularRatio p q T = dbl (totalDuhamel p q) T / (susceptibility p q * T) := by
  by_cases hT : T = 0
  · simp [triangularRatio,hT]
  have hc := continuous_totalDuhamel p q hβ
  have he : T * (∫ t in (0:ℝ)..T, (1 - t/T) * totalDuhamel p q t) =
      dbl (totalDuhamel p q) T := by
    rw [dbl,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hc.const_mul T).intervalIntegrable _ _)
        ((show Continuous (fun t => t * totalDuhamel p q t) from
          continuous_id.mul hc).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ => by field_simp
  rw [triangularRatio,← he]
  have hχ := susceptibility_pos p q
  field_simp

theorem triangular_cesaro (hβ : 0 < p.β) (T : ℝ) :
    triangularRatio p q T =
      1 / susceptibility p q * (1 / T * ∫ s in (0:ℝ)..T, unweightedDuhamel p q s) := by
  have he : (∫ s in (0:ℝ)..T, unweightedDuhamel p q s) =
      dbl (totalDuhamel p q) T - dbl (totalDuhamel p q) 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_dbl (continuous_totalDuhamel p q hβ) t)
      ((continuous_unweightedDuhamel p q hβ).intervalIntegrable 0 T)
  rw [triangular_eq_dbl p q hβ,he,show dbl (totalDuhamel p q) 0 = 0 by simp [dbl]]
  ring

theorem triangular_compare (hβ : 0 < p.β) (hT : 0 < T) :
    0 ≤ lineDiffusion p q T / (2 * susceptibility p q) - triangularRatio p q T ∧
    lineDiffusion p q T / (2 * susceptibility p q) - triangularRatio p q T ≤
      triangularConstant p q / T := by
  have hχ := susceptibility_pos p q
  have he : lineDiffusion p q T / (2 * susceptibility p q) - triangularRatio p q T =
      (tD (lineDiffusion p q) T - 2 * dbl (totalDuhamel p q) T) /
        (2 * susceptibility p q * T) := by
    rw [triangular_eq_dbl p q hβ,tD]
    field_simp
  obtain ⟨hl,hu⟩ := line_compareE p q hβ hT
  rw [he,triangularConstant,← div_mul_eq_div_div]
  exact ⟨div_nonneg hl (by positivity),div_le_div_of_nonneg_right hu (by positivity)⟩

theorem triangular_isBigO (hβ : 0 < p.β) :
    Asymptotics.IsBigO atTop
      (fun T => triangularRatio p q T - lineDiffusion p q T / (2 * susceptibility p q))
      (fun T : ℝ => T⁻¹) := by
  refine Asymptotics.IsBigO.of_bound (triangularConstant p q) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  obtain ⟨hl,hu⟩ := triangular_compare p q hβ hT
  rw [Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg hl,Real.norm_of_nonneg (by positivity),
    ← div_eq_mul_inv]
  exact hu

theorem triangular_error_le_one (hβ : 0 < p.β) :
    ∀ᶠ T in atTop, lineDiffusion p q T / (2 * susceptibility p q) - triangularRatio p q T ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (triangularConstant p q)]
    with T hT hC
  exact (triangular_compare p q hβ hT).2.trans ((div_le_one hT).mpr hC)

/-- Pointwise divergence of the second-moment quotient passes to the triangular response. -/
theorem triangular_tendsto (hβ : 0 < p.β)
    (hd : Tendsto (lineDiffusion p q) atTop atTop) :
    Tendsto (triangularRatio p q) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  have hχ := susceptibility_pos p q
  filter_upwards [triangular_error_le_one p q hβ,
    hd.eventually_ge_atTop ((A+1)*(2*susceptibility p q))] with T hT h
  linarith [(le_div_iff₀ (by positivity : 0 < 2*susceptibility p q)).mpr h]

/-- The dyadic average diverges even without a pointwise-in-time lower bound. -/
theorem dyadic_diffusion_tendsto (hc : Criterion (lineDiffusion p q)) :
    Tendsto (fun T : ℝ => 1 / T * ∫ t in T..(2*T), lineDiffusion p q t) atTop atTop := by
  obtain ⟨c,hc,ha⟩ := hc.averages
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)).const_mul_atTop hc
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [ha,he.eventually_ge_atTop A] with T h h'
  exact h'.trans h.2.2.2

theorem triangular_unbounded (hβ : 0 < p.β) (hc : Criterion (lineDiffusion p q)) (K : ℝ) :
    ¬ ∀ᶠ T in atTop, triangularRatio p q T ≤ K := by
  intro h
  let B := (K+1)*(2*susceptibility p q)
  have hχ := susceptibility_pos p q
  have hb : ∀ᶠ t in atTop, lineDiffusion p q t ≤ B := by
    filter_upwards [h,triangular_error_le_one p q hβ] with t h h'
    exact (div_le_iff₀ (by positivity : 0 < 2*susceptibility p q)).mp (by linarith)
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp hb
  obtain ⟨T,hT,h₀,hD⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((eventually_ge_atTop t₀).and ((dyadic_diffusion_tendsto p q hc).eventually_gt_atTop B))).exists
  have hi := intervalIntegral.integral_mono_on (μ := volume) (a := T) (b := 2*T)
    (g := fun _ => B) (by linarith) (hc.continuous.intervalIntegrable _ _)
    (by simp) (fun t hmem => ht t (h₀.trans hmem.1))
  rw [intervalIntegral.integral_const,smul_eq_mul,show 2*T-T = T by ring] at hi
  apply (not_le_of_gt hD)
  rw [one_div_mul_eq_div,div_le_iff₀ hT,mul_comm B]
  exact hi

/-- Arbitrarily far out in time the unweighted Duhamel integral exceeds any fixed level. -/
theorem unweighted_unbounded (hβ : 0 < p.β) (hc : Criterion (lineDiffusion p q)) (K : ℝ) :
    ¬ ∀ᶠ T in atTop, unweightedDuhamel p q T ≤ K := by
  intro h
  obtain ⟨t₀,ht⟩ := eventually_atTop.mp h
  have hcont := continuous_unweightedDuhamel p q hβ
  obtain ⟨M,hM⟩ := ((show IsCompact (Set.Icc 0 t₀) from isCompact_Icc).image hcont).bddAbove
  have hb (t : ℝ) (h : 0 ≤ t) : unweightedDuhamel p q t ≤ max M K := by
    rcases le_total t t₀ with h'|h'
    · exact (hM ⟨t,⟨h,h'⟩,rfl⟩).trans (le_max_left ..)
    · exact (ht t h').trans (le_max_right ..)
  apply triangular_unbounded p q hβ hc (1/susceptibility p q * max M K)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hi := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := T)
    (g := fun _ => max M K) hT.le (hcont.intervalIntegrable _ _)
    (by simp) (fun t hmem => hb t hmem.1)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  rw [triangular_cesaro p q hβ]
  apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (susceptibility_pos p q).le)
  rw [one_div_mul_eq_div,div_le_iff₀ hT,mul_comm (max M K)]
  exact hi

theorem unweighted_no_limit (hβ : 0 < p.β) (hc : Criterion (lineDiffusion p q)) :
    ¬ ∃ L : ℝ, Tendsto (unweightedDuhamel p q) atTop (𝓝 L) := by
  rintro ⟨L,hL⟩
  apply unweighted_unbounded p q hβ hc (L+1)
  exact (hL.eventually (gt_mem_nhds (by linarith : L < L+1))).mono (fun _ ht => ht.le)

theorem spin_unweighted_no_limit (hβ : 0 < p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (unweightedDuhamel p .spin) atTop (𝓝 L) :=
  unweighted_no_limit p .spin hβ (line_criterion p hβ.le hf hU)

theorem charge_unweighted_no_limit (hβ : 0 < p.β) (hμ : p.μ = 0) (hU : p.U ≠ 0) :
    ¬ ∃ L : ℝ, Tendsto (unweightedDuhamel p .charge) atTop (𝓝 L) := by
  have hc := line_criterion p.shiba hβ.le hμ (neg_ne_zero.mpr hU)
  have he : lineDiffusion p.shiba .spin = lineDiffusion p .charge := by
    simpa only [Model.shiba_shiba] using
      (show lineDiffusion p.shiba .spin = lineDiffusion p.shiba.shiba .charge from
        lineDiffusion_shiba _)
  exact unweighted_no_limit p .charge hβ (he ▸ hc)

end Hubbard.Line
