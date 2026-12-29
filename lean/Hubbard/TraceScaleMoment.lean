module

public import Hubbard.TraceScaleBudget

/-! # The moments of the sum of the polynomial tests -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Hubbard.TraceBudget
open TraceBrownian TraceSystem
open Finset (range)

def signal (r : ℝ) := ∫ ω, m ω * f' r ω ∂prob
def polySignal (r : ℝ) := ∫ ω, m ω * slope (approximant r) ω ∂prob
def totalSignal (j k : ℕ) := ∫ ω, m ω * slope (tests j k) ω ∂prob
def totalVariance (j k : ℕ) := ∫ ω, m ω ^ 2 * eval (tests j k) 0 ω ^ 2 ∂prob
def dyadicSum (j k : ℕ) := ∑ i ∈ range k, f (dyad j i) 0

theorem signal_dist {r : ℝ} (hr : 2 ≤ r) :
    |polySignal r - signal r| ≤ lpNorm m 2 prob * (1/r^2) := by
  have hm := memLp_m (p := 2) (by finiteness)
  have ha := approximation hr
  have hi : Integrable (fun ω => m ω * slope (approximant r) ω) prob :=
    hm.integrable_mul (memLp_slope_approximant hr)
  rw [polySignal,signal,← integral_sub hi (integrable_m_f' r)]
  simp_rw [← mul_sub]
  exact (TraceLp.cauchy hm ha.2.1).trans (mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left lpNorm_nonneg).trans ha.2.2) lpNorm_nonneg)

theorem signal_limit :
    Tendsto (fun r => polySignal r - signal r) atTop (𝓝 0) := by
  have hh := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0) :
    Tendsto (fun r : ℝ => r^2) atTop atTop) (a := (1:ℝ))
  have hh' := hh.const_mul (lpNorm m 2 prob)
  rw [mul_zero] at hh'
  exact squeeze_zero_norm' ((eventually_ge_atTop (2:ℝ)).mono fun _ h => signal_dist h) hh'

theorem totalSignal_eq {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    totalSignal j k = ∑ i ∈ range k, polySignal (dyad j i) := by
  have he : ∀ᵐ ω ∂prob, m ω * slope (tests j k) ω =
      ∑ i ∈ range k, m ω * slope (approximant (dyad j i)) ω := by
    filter_upwards [slope_tests hj k] with ω h
    rw [h,Finset.sum_apply,Finset.mul_sum]
  refine (integral_congr_ae he).trans (integral_finsetSum _ fun i _ => ?_)
  exact (memLp_m (p := 2) (by finiteness)).integrable_mul
    (memLp_slope_approximant (dyad_ge hj i))

theorem dyadic_sum_error {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    lpNorm (eval (tests j k) 0 - dyadicSum j k) 4 prob ≤ 2 := by
  let g := fun i => eval (approximant (dyad j i)) 0 - f (dyad j i) 0
  have he : eval (tests j k) 0 - dyadicSum j k =ᵐ[prob] ∑ i ∈ range k, g i := by
    filter_upwards [eval_tests j k] with ω h
    simp only [g,dyadicSum,Pi.sub_apply,Finset.sum_apply,h,Finset.sum_sub_distrib]
  rw [TraceLp.congr 4 he]
  refine (lpNorm_sum_le (fun i _ => (approximation (dyad_ge hj i)).1) (by norm_num)).trans ?_
  have ht (i : ℕ) (_ : i ∈ range k) : lpNorm (g i) 4 prob ≤ (1/2:ℝ)^i := by
    have ha := approximation (dyad_ge hj i)
    refine ((le_add_of_nonneg_right lpNorm_nonneg).trans ha.2.2).trans ?_
    rw [div_pow,one_pow]
    have h : (2:ℝ)^i ≤ dyad j i := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left ..)
    exact one_div_le_one_div_of_le (by positivity) (h.trans
      (le_self_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans (dyad_ge hj i)) (by decide)))
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact (Finset.sum_le_sum ht).trans ((hg.summable.sum_le_tsum _
    (fun _ _ => by positivity)).trans_eq (by rw [hg.tsum_eq]; norm_num))

theorem norm_tests {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    lpNorm (eval (tests j k) 0) 4 prob ≤ lpNorm (dyadicSum j k) 4 prob + 2 := by
  have h : MemLp (dyadicSum j k) 4 prob := memLp_finsetSum' _ fun _ _ => memLp_f _
  have hu := lpNorm_add_le h (g := eval (tests j k) 0 - dyadicSum j k) (by norm_num)
  rw [add_sub_cancel] at hu
  exact hu.trans (add_le_add le_rfl (dyadic_sum_error hj k))

theorem memLp_tests {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    MemLp (eval (tests j k) 0) 4 prob := by
  have he : eval (tests j k) 0 =ᵐ[prob] ∑ i ∈ range k, eval (approximant (dyad j i)) 0 := by
    filter_upwards [eval_tests j k] with ω h
    rw [Finset.sum_apply,h]
  exact (memLp_congr_ae he).mpr (memLp_finsetSum' _ fun i _ =>
    memLp_eval_approximant (dyad_ge hj i))

theorem variance_bound {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    totalVariance j k ≤ (lpNorm m 4 prob * (lpNorm (dyadicSum j k) 4 prob + 2))^2 := by
  let _ := TraceLp.four
  have hm := memLp_m (p := 4) (by finiteness)
  have he := memLp_tests hj k
  have hh := hm.mul he (r := 2)
  have hc := TraceLp.cauchy hh hh
  have hb : lpNorm (m * eval (tests j k) 0) 2 prob ≤
      lpNorm m 4 prob * (lpNorm (dyadicSum j k) 4 prob + 2) :=
    (TraceLp.holder hm he).trans (mul_le_mul_of_nonneg_left (norm_tests hj k) lpNorm_nonneg)
  rw [totalVariance]
  simp_rw [← mul_pow,sq]
  exact ((le_abs_self _).trans hc).trans (mul_self_le_mul_self lpNorm_nonneg hb)

end Hubbard.TraceBudget
