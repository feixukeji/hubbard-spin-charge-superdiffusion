module

public import Hubbard.Current
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory intervalIntegral
namespace Hubbard

/-- The one-sided Green--Kubo double integral. -/
def dbl (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * (∫ s in (0 : ℝ)..t, f s) - ∫ s in (0 : ℝ)..t, s * f s

lemma hasDerivAt_dbl {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (dbl f) (∫ s in (0 : ℝ)..t, f s) t := by
  have h1 := integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hg : Continuous fun s => s * f s := continuous_id.mul hf
  have h2 := integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h3 := (hasDerivAt_id t).mul h1
  have h4 := h3.sub h2
  refine (show HasDerivAt (dbl f) _ t from h4).congr_deriv ?_
  simp [dbl]

lemma continuous_dbl {f : ℝ → ℝ} (hf : Continuous f) : Continuous (dbl f) := by
  exact continuous_iff_continuousAt.2 (fun t => (hasDerivAt_dbl hf t).continuousAt)

lemma dbl_sub_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {t c : ℝ} (ht : 0 ≤ t)
    (h : ∀ s, 0 ≤ s → s ≤ t → |f s - g s| ≤ c) : |dbl f t - dbl g t| ≤ t ^ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0 le_rfl ht)
  have e : dbl f t - dbl g t = ∫ s in (0 : ℝ)..t, (t - s) * (f s - g s) := by
    have i1 : ∀ {u : ℝ → ℝ}, Continuous u → IntervalIntegrable u volume 0 t :=
      fun hu => hu.intervalIntegrable 0 t
    have key : ∀ {u : ℝ → ℝ}, Continuous u → dbl u t = ∫ s in (0 : ℝ)..t, (t - s) * u s := by
      intro u hu
      rw [dbl, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (i1 (hu.const_mul t))
          (i1 (show Continuous fun s => s * u s from continuous_id.mul hu))]
      refine integral_congr fun s _ => by ring
    rw [key hf, key hg, ← intervalIntegral.integral_sub]
    · refine integral_congr fun s _ => by ring
    · exact i1 ((continuous_const.sub continuous_id).mul hf)
    · exact i1 ((continuous_const.sub continuous_id).mul hg)
  rw [e]
  have hbound := norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := t * c)
    (f := fun s => (t - s) * (f s - g s)) (fun s hs => by
      rw [Set.uIoc_of_le ht] at hs
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hs.2])]
      exact mul_le_mul (by linarith [hs.1]) (h s hs.1.le hs.2) (abs_nonneg _) ht)
  rw [sub_zero, abs_of_nonneg ht, Real.norm_eq_abs] at hbound
  calc
    _ ≤ _ := hbound
    _ = _ := by ring

/-- The triangular integral on a symmetric interval for an even function. -/
lemma mul_integral_eq_dbl {f : ℝ → ℝ} (hf : Continuous f) (he : ∀ s, f (-s) = f s) {t : ℝ}
    (ht : 0 ≤ t) : t * ∫ s in (-t)..t, (1 - |s| / t) * f s = 2 * dbl f t := by
  have htri : t * ∫ s in (-t)..t, (1 - |s| / t) * f s =
      t * (∫ s in (-t)..t, f s) - ∫ s in (-t)..t, |s| * f s := by
    by_cases h0 : t = 0
    · simp [h0]
    · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub]
      · refine integral_congr fun s _ => by field_simp
      · exact (hf.const_mul t).intervalIntegrable _ _
      · exact (continuous_abs.mul hf).intervalIntegrable _ _
  rw [htri]
  have key : ∀ {g : ℝ → ℝ}, Continuous g → (∀ s, g (-s) = g s) →
      ∫ s in (-t)..t, g s = 2 * ∫ s in (0 : ℝ)..t, g s := by
    intro g hg hge
    rw [← integral_add_adjacent_intervals (hg.intervalIntegrable (-t) 0)
      (hg.intervalIntegrable 0 t)]
    have hneg : ∫ s in (-t)..0, g s = ∫ s in (0 : ℝ)..t, g s := by
      have h1 := integral_comp_neg (a := 0) (b := t) g
      rw [neg_zero] at h1
      rw [← h1]
      exact integral_congr fun s _ => hge s
    rw [hneg]
    ring
  rw [key hf he, key (g := fun s => |s| * f s) (continuous_abs.mul hf)
    (fun s => by simp only [abs_neg, he]), dbl]
  have habs : ∫ s in (0 : ℝ)..t, |s| * f s = ∫ s in (0 : ℝ)..t, s * f s := by
    refine integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le ht] at hs
    simp only [abs_of_nonneg hs.1]
  rw [habs]
  ring

/-- The real current correlation associated with a trajectory. -/
def correlation {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (j : ℝ → V) (s : ℝ) : ℝ := inner ℝ (j 0) (j s)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {j : ℝ → V} [CompleteSpace V]

namespace Orbit

lemma stationary_inner (h : Orbit j) (s t : ℝ) :
    inner ℝ (j s) (j (s + t)) = correlation j t := by
  obtain ⟨U, hU⟩ := h.shift s
  have h0 : j s = U (j 0) := by simpa using hU 0
  have h1 : j (s + t) = U (j t) := hU t
  rw [h0, h1, U.inner_map_map]
  rfl

lemma correlation_continuous (h : Orbit j) : Continuous (correlation j) := by
  exact ((continuous_const.inner h.continuous).congr fun s => by rfl)

lemma correlation_even (h : Orbit j) (s : ℝ) : correlation j (-s) = correlation j s := by
  calc
    correlation j (-s) = inner ℝ (j (-s)) (j 0) := by
      simp [correlation, real_inner_comm]
    _ = correlation j s := by
      have hs := h.stationary_inner (-s) s
      simpa [correlation, show -s + s = 0 by ring] using hs

lemma correlation_gram_nonneg (h : Orbit j) {ι : Type*} (S : Finset ι) (c s : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ k ∈ S, c i * c k * correlation j (s i - s k) := by
  have hcorr : ∀ i k, correlation j (s i - s k) =
      inner ℝ (j (s i)) (j (s k)) := by
    intro i k
    have hs := h.stationary_inner (s k) (s i - s k)
    simpa [correlation, show s k + (s i - s k) = s i by ring, real_inner_comm] using hs.symm
  have hsum :
      (∑ i ∈ S, ∑ k ∈ S, c i * c k * correlation j (s i - s k)) =
        inner ℝ (∑ i ∈ S, c i • j (s i)) (∑ k ∈ S, c k • j (s k)) := by
    simp only [hcorr, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [real_inner_comm]
    ring
  rw [hsum]
  exact real_inner_self_nonneg

lemma integrated_inner_current (h : Orbit j) (t : ℝ) :
    inner ℝ (integrated j t) (j t) = ∫ s in (0 : ℝ)..t, correlation j (t - s) := by
  rw [integrated, real_inner_comm]
  change innerSL ℝ (j t) (∫ s in (0 : ℝ)..t, j s) = _
  rw [← (innerSL ℝ (j t)).intervalIntegral_comp_comm
    (h.continuous.intervalIntegrable 0 t)]
  refine integral_congr fun s _ => ?_
  have hs := h.stationary_inner s (t - s)
  calc
    inner ℝ (j t) (j s) = inner ℝ (j s) (j t) := real_inner_comm _ _
    _ = correlation j (t - s) := by
      simpa [show s + (t - s) = t by ring] using hs

lemma green_kubo (h : Orbit j) (t : ℝ) :
    ‖integrated j t‖ ^ 2 = 2 * dbl (correlation j) t := by
  have hder : ∀ s, HasDerivAt (fun t => ‖integrated j t‖ ^ 2)
      (2 * ∫ u in (0 : ℝ)..s, correlation j (s - u)) s := by
    intro s
    have hi : HasDerivAt (integrated j) (j s) s := by
      exact intervalIntegral.integral_hasDerivAt_right (h.continuous.intervalIntegrable 0 s)
        h.continuous.stronglyMeasurable.stronglyMeasurableAtFilter h.continuous.continuousAt
    simpa [integrated_inner_current h s] using hi.norm_sq
  have hz0 : ‖integrated j 0‖ ^ 2 = 2 * dbl (correlation j) 0 := by simp [dbl]
  have hz : ∀ s, HasDerivAt (fun t => ‖integrated j t‖ ^ 2 - 2 * dbl (correlation j) t) 0 s := by
    intro s
    have hsub := (hder s).sub ((hasDerivAt_dbl (h.correlation_continuous) s).const_mul 2)
    refine hsub.congr_deriv ?_
    have hcomp : (∫ u in (0 : ℝ)..s, correlation j (s - u)) =
        ∫ u in (0 : ℝ)..s, correlation j u := by
      rw [integral_comp_sub_left (fun v => correlation j v) s]
      simp
    rw [hcomp]
    ring
  have hcst := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => by simpa using (hz s).deriv) t 0
  calc
    ‖integrated j t‖ ^ 2 = 2 * dbl (correlation j) t +
        (‖integrated j t‖ ^ 2 - 2 * dbl (correlation j) t) := by ring
    _ = 2 * dbl (correlation j) t +
        (‖integrated j 0‖ ^ 2 - 2 * dbl (correlation j) 0) := by rw [hcst]
    _ = 2 * dbl (correlation j) t := by rw [hz0]; ring

lemma green_kubo_diffusion (h : Orbit j) (t : ℝ) :
    tD (diffusion j) t = 2 * dbl (correlation j) t := by
  rw [tD_diffusion, h.green_kubo]

end Orbit
end Hubbard


