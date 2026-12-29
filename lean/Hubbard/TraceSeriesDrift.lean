module

public import Hubbard.TraceSeries
public import Hubbard.TraceDriftBound
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Differentiating the spectral series on the Brownian probability space

At fixed spectral parameter the estimate on a disk of complex drifts uses
only real drift samples. Cauchy's estimate on a smaller disk then gives a
summable majorant for the derivatives on a real interval around zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian Finset Polynomial

def nodeMass (q : ℕ) (i : Fin (q+1)) : ℝ :=
  ((q:ℝ)^q / q.factorial) * q.choose i.val

def driftMass (q : ℕ) (ω : Ω) :=
  ∑ i, nodeMass q i * ‖X q (driftUnitNode q i) ω‖

theorem nodeMass_nonneg (q : ℕ) (i : Fin (q+1)) : 0 ≤ nodeMass q i := by
  unfold nodeMass; positivity

theorem nodeMass_le (q : ℕ) : ∑ i, nodeMass q i ≤ Real.exp 2 ^ q := by
  have hs : (∑ i : Fin (q+1), (q.choose i.val : ℝ)) = (2:ℝ)^q := by
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun i => q.choose i), Nat.sum_range_choose]
    push_cast
    rfl
  simp only [nodeMass,← mul_sum,hs]
  rw [div_mul_eq_mul_div,mul_comm ((q:ℝ)^q),← mul_pow,← Real.exp_nat_mul,mul_comm (q:ℝ) 2]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _

theorem integral_X_le (q : ℕ) (ξ : ℝ) (hξ : |ξ| ≤ 1) (R : ℝ) (hR : 0 < R) :
    (∫ ω, ‖X q ξ ω‖ ∂prob) ≤ 2 * Real.exp (10*R^2) / R^q := by
  have hi := memLp_X q 1 ξ
  have hh := eLpNorm_le_eLpNorm_of_exponent_le (μ := prob) (f := X q ξ)
    (by norm_num : (1:ℝ≥0∞) ≤ ↑(2*1:ℕ))
  rw [← ofReal_lpNorm hi,← ofReal_lpNorm (hi.mono_exponent (by norm_num : (1:ℝ≥0∞) ≤ ↑(2*1:ℕ))),
    lpNorm_one_eq_integral_norm hi.aestronglyMeasurable] at hh
  have hu := (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ lpNorm (X q ξ) (↑(2*1:ℕ):ℝ≥0∞) prob
    from lpNorm_nonneg)).mp hh
  exact hu.trans (by simpa only [Nat.cast_one,mul_one] using lpNorm_X_le_div q 1 ξ le_rfl hξ R hR)

theorem integrable_driftMass (q : ℕ) : Integrable (driftMass q) prob :=
  integrable_finsetSum _ fun i _ =>
    ((memLp_X q 1 _).integrable (by norm_num)).norm.const_mul _

theorem integral_driftMass_le (q : ℕ) (R : ℝ) (hR : 0 < R) :
    (∫ ω, driftMass q ω ∂prob) ≤ Real.exp 2 ^ q * (2 * Real.exp (10*R^2) / R^q) := by
  unfold driftMass
  rw [integral_finsetSum _ (fun i _ =>
    ((memLp_X q 1 (driftUnitNode q i)).integrable (by norm_num)).norm.const_mul _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (nodeMass_le q) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_X_le q _ (abs_driftUnitNode_le q i) R hR)
    (nodeMass_nonneg q i)

theorem ae_summable_driftMass (z : ℂ) :
    ∀ᵐ ω ∂prob, Summable (fun q => ‖z‖^q * driftMass q ω) := by
  let R := 2*Real.exp 2*(‖z‖+1)
  have hR : 0 < R := by unfold R; positivity
  let Y := fun q ω => ‖z‖^q * driftMass q ω
  have hn (q ω) : 0 ≤ Y q ω := mul_nonneg (by positivity)
    (sum_nonneg fun i _ => mul_nonneg (nodeMass_nonneg _ _) (norm_nonneg _))
  have hr : ‖z‖ * Real.exp 2 / R < 1 := by
    rw [div_lt_one hR]
    dsimp only [R]
    nlinarith [Real.exp_pos 2,mul_nonneg (norm_nonneg z) (Real.exp_pos 2).le]
  have hg := (summable_geometric_of_lt_one (by positivity) hr).mul_left
    (2*Real.exp (10*R^2))
  have hh : ∑' q, eLpNorm (Y q) 1 prob < ∞ := by
    refine lt_of_le_of_lt (tsum_le_tsum fun q => ?_) hg.tsum_ofReal_lt_top
    have hi : Integrable (Y q) prob := (integrable_driftMass q).const_mul _
    rw [eLpNorm_one_eq_lintegral_eNorm hi.1,← ofReal_integral_norm_eq_lintegral_eNorm hi]
    apply ENNReal.ofReal_le_ofReal
    simp_rw [Real.norm_of_nonneg (hn _ _)]
    unfold Y
    rw [integral_const_mul,div_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left (integral_driftMass_le q R hR) (by positivity)).trans_eq ?_
    unfold R
    ring
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl hh.ne] with ω hω
  simpa only [Real.norm_of_nonneg (hn _ _)] using hω

theorem driftMass_le {ω : Ω} (h : ∀ q ξ, X q ξ ω = (XPoly q ω).eval (ξ:ℂ))
    (q : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖(XPoly q ω).eval z‖ ≤ driftMass q ω := by
  have hd : (XPoly q ω).degree < ↑(univ : Finset (Fin (q+1))).card := by
    refine lt_of_le_of_lt degree_le_natDegree ?_
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le (natDegree_XPoly q ω)
  have he := congrArg (Polynomial.eval z)
    (Lagrange.eq_interpolate (driftUnitNode_injective q).injOn hd)
  rw [he,Lagrange.interpolate_apply,eval_finsetSum]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  rw [eval_mul,eval_C,norm_mul,mul_comm,h]
  exact mul_le_mul_of_nonneg_right (norm_eval_driftUnitBasis_le q i hz) (norm_nonneg _)

theorem ae_series_deriv (z : ℂ) :
    ∀ᵐ ω ∂prob, HasDerivAt (fun ξ : ℝ => series z ξ ω) (seriesDerivative z ω) 0 := by
  filter_upwards [ae_all_X_eq_eval,ae_summable_driftMass z] with ω hω hs
  let f := fun q (x : ℝ) => z^q * X q x ω
  let F := fun q (x : ℝ) => z^q * (XPoly q ω).derivative.eval (x:ℂ)
  have hd (q x) : HasDerivAt (f q) (F q x) x := by
    simp only [f,hω]
    exact ((XPoly q ω).hasDerivAt (x:ℂ)).comp_ofReal.const_mul _
  have h' (q x) (hx : x ∈ Set.Ioo (-(1/2:ℝ)) (1/2)) :
      ‖F q x‖ ≤ 2 * (‖z‖^q * driftMass q ω) := by
    have hb : ∀ w ∈ Metric.sphere (x:ℂ) (1/2), ‖(XPoly q ω).eval w‖ ≤ driftMass q ω := by
      intro w hw
      apply driftMass_le hω
      have he := norm_sub_norm_le w (x:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs] at he
      rw [Metric.mem_sphere,dist_eq_norm] at hw
      linarith [abs_lt.mpr hx]
    have ha := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 1
      (by norm_num : (0:ℝ) < 1/2) (XPoly q ω).differentiable.diffContOnCl hb
    rw [iteratedDeriv_one,Polynomial.deriv] at ha
    unfold F
    rw [norm_mul,norm_pow,mul_left_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (by norm_num at ha; linarith) (by positivity)
  have h₀ : Summable fun q => f q 0 := by
    refine hs.of_norm_bounded fun q => ?_
    unfold f
    rw [hω,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (driftMass_le hω q (by simp)) (by positivity)
  have h := hasDerivAt_tsum_of_isPreconnected (hs.mul_left 2) isOpen_Ioo isPreconnected_Ioo
    (fun q x _ => hd q x) h' (by norm_num) h₀ (show (0:ℝ) ∈ Set.Ioo (-(1/2:ℝ)) (1/2) by norm_num)
  refine h.congr_deriv ?_
  exact tsum_congr fun q => congrArg (z^q * ·)
    (((XPoly q ω).hasDerivAt (0:ℂ)).comp_ofReal.deriv.symm.trans
      (by simp only [Xd,hω]))

end Hubbard.TraceSystem
