module

public import Hubbard.Spectral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The symmetric Duhamel multiplier

The imaginary-time integral of a transition of frequency ω differs from
the symmetric weight by the factor gβ. Zero frequency is included. The
quadratic estimate at zero cancels the Green–Kubo denominator.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory

namespace Hubbard

def tanhRatio (x : ℝ) : ℝ := if x = 0 then 1 else Real.tanh x / x

@[simp] theorem tanhRatio_zero : tanhRatio 0 = 1 := by simp [tanhRatio]

@[simp] theorem tanhRatio_neg (x : ℝ) : tanhRatio (-x) = tanhRatio x := by
  simp [tanhRatio, Real.tanh_neg]

private theorem sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) :
    Real.sinh x ≤ x * Real.cosh x := by
  have hi := Real.continuous_cosh.intervalIntegrable (μ := volume) 0 x
  have h := intervalIntegral.integral_mono_on hx hi
    (intervalIntegrable_const (c := Real.cosh x)) fun u hu =>
      Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg hu.1, abs_of_nonneg hx]; exact hu.2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => Real.hasDerivAt_sinh u) hi, Real.sinh_zero,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, sub_zero] at h
  exact h

private theorem tanhRatio_le_of_pos {x : ℝ} (hx : 0 < x) :
    0 < tanhRatio x ∧ tanhRatio x ≤ 1 ∧ 1 - tanhRatio x ≤ x^2 := by
  have hc := Real.cosh_pos x
  have h1 := Real.one_le_cosh x
  have h2 := Real.self_le_sinh_iff.mpr hx.le
  have h3 := sinh_le_mul_cosh hx.le
  have h4 : 1 / Real.cosh x ≤ tanhRatio x := by
    rw [tanhRatio, ite_eq_right hx.ne', Real.tanh_eq_sinh_div_cosh, le_div_iff₀ hx,
      div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right h2 hc.le
  refine ⟨lt_of_lt_of_le (by positivity) h4, ?_, ?_⟩
  · rw [tanhRatio, ite_eq_right hx.ne', Real.tanh_eq_sinh_div_cosh, div_le_one hx,
      div_le_iff₀ hc]
    exact h3
  · apply (sub_le_sub_left h4 1).trans
    have h5 := pow_le_pow_left₀ (hx.le.trans h2) h3 2
    rw [mul_pow] at h5
    have h6 : 1 / Real.cosh x ^ 2 ≤ 1 / Real.cosh x :=
      one_div_le_one_div_of_le hc (by nlinarith)
    apply (sub_le_sub_left h6 1).trans
    rw [sub_le_comm, le_div_iff₀ (by positivity)]
    linarith [Real.cosh_sq_sub_sinh_sq x]

theorem tanhRatio_bounds (x : ℝ) :
    0 < tanhRatio x ∧ tanhRatio x ≤ 1 ∧ 1 - tanhRatio x ≤ x^2 := by
  rcases lt_trichotomy x 0 with h | h | h
  · simpa only [tanhRatio_neg, neg_sq] using tanhRatio_le_of_pos (neg_pos.mpr h)
  · simp [h]
  · exact tanhRatio_le_of_pos h

theorem tanhRatio_continuous : Continuous tanhRatio := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt, tanhRatio_zero]
    have ht : Tendsto (fun y : ℝ => 1 - y^2) (𝓝 0) (𝓝 1) := by
      simpa using (show Continuous (fun y : ℝ => 1 - y^2) by fun_prop).tendsto (0:ℝ)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
      (fun y => sub_le_comm.mp (tanhRatio_bounds y).2.2) (fun y => (tanhRatio_bounds y).2.1)
  · have ht := Real.continuous_sinh.div Real.continuous_cosh
      (fun y => (Real.cosh_pos y).ne')
    refine (ht.continuousAt.div continuousAt_id hx).congr_of_eventuallyEq ?_
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp only [tanhRatio, ite_eq_right hy, Real.tanh_eq_sinh_div_cosh, Pi.div_apply, id_eq]

/-- The multiplier for the symmetrized spectral measure in equation (mult). -/
def gBeta (β ω : ℝ) : ℝ := tanhRatio (β * ω / 2)

@[simp] theorem gBeta_zero (β : ℝ) : gBeta β 0 = 1 := by simp [gBeta]

@[simp] theorem gBeta_neg (β ω : ℝ) : gBeta β (-ω) = gBeta β ω := by
  simp only [gBeta, mul_neg, neg_div, tanhRatio_neg]

theorem gBeta_bounds (β ω : ℝ) : 0 < gBeta β ω ∧ gBeta β ω ≤ 1 :=
  ⟨(tanhRatio_bounds _).1, (tanhRatio_bounds _).2.1⟩

theorem gBeta_continuous (β : ℝ) : Continuous (gBeta β) :=
  tanhRatio_continuous.comp (show Continuous (fun ω : ℝ => β * ω / 2) by fun_prop)

theorem gBeta_quadratic (β ω : ℝ) : 1 - gBeta β ω ≤ (β * ω / 2)^2 :=
  (tanhRatio_bounds _).2.2

theorem gBeta_error (β ω : ℝ) : 1 - gBeta β ω ≤ min ((β*ω/2)^2) |β*ω/2| := by
  refine le_min (gBeta_quadratic β ω) ?_
  rcases le_total |β*ω/2| 1 with h | h
  · apply (gBeta_quadratic β ω).trans
    rw [← sq_abs]
    nlinarith [abs_nonneg (β*ω/2)]
  · linarith [(gBeta_bounds β ω).1]

/-- A primitive on each nonzero frequency. -/
theorem duhamelMultiplier_eq {β ω : ℝ} (hb : β ≠ 0) (hw : ω ≠ 0) :
    duhamelMultiplier β ω = (1 - Real.exp (-β*ω)) / (β*ω) := by
  have hd (u : ℝ) : HasDerivAt (fun u : ℝ => -Real.exp (-u*ω) / ω)
      (Real.exp (-u*ω)) u := by
    refine (((((hasDerivAt_id' u).neg.mul_const ω).exp).neg).div_const ω).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
  have hi : IntervalIntegrable (fun u => Real.exp (-u*ω)) volume 0 β :=
    (show Continuous _ by fun_prop).intervalIntegrable _ _
  rw [duhamelMultiplier, ite_eq_right hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi]
  simp only [neg_zero, zero_mul, Real.exp_zero]
  field_simp
  ring

theorem duhamelMultiplier_factor {β : ℝ} (hb : β ≠ 0) (ω : ℝ) :
    duhamelMultiplier β ω = (1 + Real.exp (-β * ω)) / 2 * gBeta β ω := by
  by_cases hw : ω = 0
  · subst ω
    rw [duhamelMultiplier_at_zero hb, gBeta_zero]
    norm_num
  let x := β * ω / 2
  have hx : x ≠ 0 := by dsimp [x]; exact div_ne_zero (mul_ne_zero hb hw) (by norm_num)
  have he : Real.exp (-β * ω) = Real.exp (-x) / Real.exp x := by
    rw [← Real.exp_sub]
    congr 1
    dsimp [x]
    ring
  have he' : β * ω = 2 * x := by dsimp [x]; ring
  rw [duhamelMultiplier_eq hb hw, he]
  change _ = _ * tanhRatio x
  rw [tanhRatio, ite_eq_right hx, Real.tanh_eq, he']
  have hp := Real.exp_pos x
  have hn := Real.exp_pos (-x)
  field_simp

/-- Detailed balance for a pair of levels, including degenerate pairs. -/
theorem duhamel_level_weight {β : ℝ} (hb : β ≠ 0) (m n Z : ℝ) :
    (Real.exp (-β*m) / Z) * duhamelMultiplier β (n-m) =
      ((Real.exp (-β*m) / Z + Real.exp (-β*n) / Z) / 2) * gBeta β (n-m) := by
  have he : Real.exp (-β*n) = Real.exp (-β*m) * Real.exp (-β*(n-m)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [duhamelMultiplier_factor hb, he]
  ring

theorem kernel_gBeta_error (β t ω : ℝ) :
    0 ≤ kernel t ω * (1 - gBeta β ω) ∧ kernel t ω * (1 - gBeta β ω) ≤ β^2 := by
  have hk := (kernel_bounds t ω).1
  refine ⟨mul_nonneg hk (sub_nonneg.mpr (gBeta_bounds β ω).2), ?_⟩
  by_cases hw : ω = 0
  · simp [hw, sq_nonneg]
  apply (mul_le_mul_of_nonneg_left (gBeta_quadratic β ω) hk).trans
  rw [kernel, ite_eq_right hw]
  calc
    _ = (1 - Real.cos (t*ω)) / 2 * β^2 := by field_simp
    _ ≤ 1 * β^2 := mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (t*ω)]) (sq_nonneg _)
    _ = _ := one_mul _

end Hubbard

