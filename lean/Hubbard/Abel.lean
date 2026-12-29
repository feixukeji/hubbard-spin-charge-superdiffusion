/-
Portions adapted from Conseq.lean in feixukeji/heisenberg-spin-superdiffusion.
Copyright 2026 Xulei Sun. Released under the Apache License 2.0.
Modified for the finite-temperature Hubbard estimates and Lean 4.36.
-/
module

public import Hubbard.Powers
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Abel broadening (Section 6.1)

First bound the Laplace integral, with the broadening written as 1/T.
The final theorem takes the Kubo identity with an O(ε) error as a hypothesis.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
namespace Hubbard

variable {D : ℝ → ℝ}

namespace Motion

/-- the Laplace integrand is integrable -/
lemma laplace_integrable (h : Motion D) {T : ℝ} (hT : 0 < T) :
    IntegrableOn (fun t => Real.exp (-t / T) * (t * D t)) (Set.Ioi 0) := by
  have hc : Continuous fun t => Real.exp (-t / T) * (t * D t) :=
    (Real.continuous_exp.comp (continuous_neg.div_const T)).mul h.cont
  refine integrable_of_isBigO_exp_neg (b := 1 / (2 * T)) (by positivity) hc.continuousOn ?_
  obtain ⟨K, hK, hq⟩ := h.quad
  refine Asymptotics.IsBigO.of_bound (8 * K * T ^ 2) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have h1 := hq t ht
  have h0 := h.E_nonneg ht
  unfold tD at h0 h1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.exp_pos _).le]
  have h2 := Real.pow_div_factorial_le_exp (t / (2 * T)) (by positivity) 2
  have h3 : t ^ 2 ≤ 8 * T ^ 2 * Real.exp (t / (2 * T)) := by
    have e : (t / (2 * T)) ^ 2 / ((2 : ℕ).factorial : ℝ) = t ^ 2 / (8 * T ^ 2) := by
      norm_num [Nat.factorial]; field_simp; norm_num
    rw [e, div_le_iff₀ (by positivity)] at h2; linarith
  have e2 : Real.exp (-t / T) * Real.exp (t / (2 * T)) = Real.exp (-(1 / (2 * T)) * t) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  calc _ ≤ Real.exp (-t / T) * (K * (8 * T ^ 2 * Real.exp (t / (2 * T)))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h3 hK)) (Real.exp_pos _).le
    _ = 8 * K * T ^ 2 * (Real.exp (-t / T) * Real.exp (t / (2 * T))) := by ring
    _ = _ := by rw [e2]

/-- The kernel on the first time window is at least exp(-1). -/
lemma laplace_lower (h : Motion D) {T : ℝ} (hT : 0 < T) :
    Real.exp (-1) * (∫ t in (0 : ℝ)..T, tD D t) ≤
      ∫ t in Set.Ioi 0, Real.exp (-t / T) * tD D t := by
  have hint := h.laplace_integrable hT
  have hsub : Set.Ioc 0 T ⊆ Set.Ioi 0 := fun t ht => ht.1
  have hm : ∫ t in Set.Ioc 0 T, Real.exp (-t / T) * tD D t
      ≤ ∫ t in Set.Ioi 0, Real.exp (-t / T) * tD D t := by
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall fun _ hx => hsub hx)
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
    exact mul_nonneg (Real.exp_pos _).le (h.E_nonneg (le_of_lt ht))
  refine le_trans ?_ hm
  rw [intervalIntegral.integral_of_le hT.le, ← integral_const_mul]
  refine setIntegral_mono_on ?_ (hint.mono_set hsub) measurableSet_Ioc fun t ht => ?_
  · exact ((h.cont.const_mul _).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  · refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (h.E_nonneg ht.1.le)
    rw [le_div_iff₀ hT]
    linarith [ht.2]

end Motion

/-- Twice the leading term in the Abel formula in units of β a². -/
def abel (D : ℝ → ℝ) (ε : ℝ) : ℝ :=
  ε ^ 2 * ∫ t in Set.Ioi 0, Real.exp (-ε * t) * tD D t

theorem Criterion.abel_lower (h : Criterion D) :
    ∃ c > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), c * ε ^ (-(1/5) : ℝ) ≤ abel D ε := by
  obtain ⟨c, hc, hav⟩ := h.averages
  refine ⟨Real.exp (-1) * c, by positivity, ?_⟩
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually hav, self_mem_nhdsWithin]
    with ε h1 hε
  change 0 < ε at hε
  have hT := inv_pos.mpr hε
  have hlo := h.laplace_lower hT
  have h2 := h1.1
  rw [one_div_mul_eq_div, le_div_iff₀ hT] at h2
  have he : (∫ t in Set.Ioi 0, Real.exp (-ε * t) * tD D t) =
      ∫ t in Set.Ioi 0, Real.exp (-t / ε⁻¹) * tD D t := by
    simp only [div_inv_eq_mul, neg_mul, mul_comm ε]
  rw [abel, he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans hlo) (sq_nonneg ε))
  rw [show (6/5 : ℝ) = 1/5 + 1 by norm_num, Real.rpow_add hT, Real.rpow_one,
    Real.inv_rpow hε.le, Real.rpow_neg hε.le]
  field_simp
  exact le_rfl

/-- If the regular conductivity has the Abel representation of Section 6.1
with an error bounded by Kε, it has the same lower exponent. -/
theorem Criterion.conductivity (h : Criterion D) (σ : ℝ → ℝ) {β a K : ℝ} (hβ : 0 < β)
    (ha : a ≠ 0) (hK : 0 ≤ K)
    (hσ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |σ ε - β * a ^ 2 / 2 * abel D ε| ≤ K * ε) :
    ∃ c > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), c * ε ^ (-(1/5) : ℝ) ≤ σ ε := by
  obtain ⟨d, hd, hab⟩ := h.abel_lower
  let c := β * a ^ 2 / 2 * d / 2
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  have hev : Tendsto (fun ε : ℝ => ε ^ (-(1/5) : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by norm_num : (0:ℝ) < 1))
  filter_upwards [hab, hσ, hev.eventually_ge_atTop (K / c), hsmall] with ε h1 h2 h3 h4
  rw [div_le_iff₀ hc] at h3
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β * a ^ 2 / 2)
  have h6 := (abs_le.mp h2).1
  unfold c at h3 ⊢
  linarith [mul_le_mul_of_nonneg_left h4 hK]

/-- The Einstein ratio diverges for every fixed positive susceptibility. -/
theorem Criterion.einstein (h : Criterion D) (σ : ℝ → ℝ) {β a K χ : ℝ} (hβ : 0 < β)
    (ha : a ≠ 0) (hK : 0 ≤ K) (hχ : 0 < χ)
    (hσ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |σ ε - β * a ^ 2 / 2 * abel D ε| ≤ K * ε) :
    Tendsto (fun ε => σ ε / χ) (𝓝[>] (0:ℝ)) atTop := by
  obtain ⟨c, hc, hb⟩ := h.conductivity σ hβ ha hK hσ
  have ht : Tendsto (fun ε : ℝ => ε ^ (-(1/5) : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (by norm_num)
  apply tendsto_atTop_mono' _ _ (ht.const_mul_atTop (div_pos hc hχ))
  filter_upwards [hb] with ε hε
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hε hχ.le

end Hubbard
