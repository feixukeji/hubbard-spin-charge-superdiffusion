module

public import Hubbard.TraceInterpValue
public import Hubbard.TraceSeriesDrift
public import Hubbard.TraceUnitary
public import Hubbard.TraceLogPlane

/-!
# The logarithmic trace observable and its drift derivative

We use the common differentiable version furnished by the spectral
series. At each fixed drift in the unit interval it agrees almost surely
with the direct solution of the Brownian matrix equation.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceLog TraceNodes Finset

def f (r ξ : ℝ) (ω : Ω) :=
  (H (series (target r) ξ ω) - r^2/2) / r

def f' (r : ℝ) (ω : Ω) := deriv (fun t => f r t ω) 0

def logPoly (r : ℝ) (N : ℕ) (ξ : ℝ) (ω : Ω) :=
  ((approx (cap N) (logDegree N)).eval
    (argument (zCurve r N (taylorDegree N) ω ξ)) - r^2/2) / r

def logPoly' (r : ℝ) (N : ℕ) (ω : Ω) := deriv (fun t => logPoly r N t ω) 0

theorem f_eq (r ξ : ℝ) :
    ∀ᵐ ω ∂prob, f r ξ ω = (H (tr (target r) ξ ω) - r^2/2) / r := by
  filter_upwards [series_eq (target r) ξ] with ω he
  rw [f,he]

theorem ae_f_deriv (r : ℝ) :
    ∀ᵐ ω ∂prob, HasDerivAt (fun t => f r t ω)
      (vel (valueAt false (target r) ω) (valueAt true (target r) ω) / r) 0 := by
  filter_upwards [ae_series_deriv (target r)] with ω he
  exact ((hasDerivAt_H he).sub_const (r^2/2)).div_const r

theorem ae_interp_bound (r : ℝ) (hr : 1 ≤ r) (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂prob, ‖interp r N false ω‖ ≤ 2 * Real.exp (2*(N:ℝ)) := by
  have h (i : Fin (N+1)) : ∀ᵐ ω ∂prob, ‖valueAt false (node r N i) ω‖ ≤ 2 := by
    filter_upwards [series_eq (node r N i) 0,
      ae_norm_tr_le_two (node r N i)] with ω he hb
    simpa only [valueAt,Bool.false_eq_true,ite_false,he] using hb
  filter_upwards [ae_all_iff.mpr h] with ω hω
  rw [interp,mul_comm]
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (sum_norm_weight_le (zero_lt_one.trans_le hr) hN) (by norm_num : (0:ℝ) ≤ 2)))
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hω i) (norm_nonneg _)

theorem curve_zero (r : ℝ) (N d : ℕ) (ω : Ω) :
    zCurve r N d ω 0 = approxZ r N d false ω := rfl

theorem ae_curve_deriv (r : ℝ) (N d : ℕ) :
    ∀ᵐ ω ∂prob, HasDerivAt (zCurve r N d ω) (approxZ r N d true ω) 0 := by
  filter_upwards [ae_all_X_eq_eval] with ω hω
  have h (q : ℕ) : HasDerivAt (fun t => X q t ω) (Xd q ω) 0 := by
    have hd : DifferentiableAt ℝ (fun t => X q t ω) 0 := by
      simp_rw [hω q]
      exact ((XPoly q ω).hasDerivAt ((0:ℝ):ℂ)).comp_ofReal.differentiableAt
    exact hd.hasDerivAt
  unfold zCurve approxZ
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
  exact HasDerivAt.fun_sum fun q _ => (h q).const_mul _

theorem cap_ge_one (N : ℕ) : 1 ≤ cap N := le_add_of_nonneg_right (sq_nonneg _)

theorem ae_logPoly_deriv (r : ℝ) (N : ℕ) :
    ∀ᵐ ω ∂prob, logPoly' r N ω =
      (1-(1-argument (approxZ r N (taylorDegree N) false ω)/cap N)^logDegree N) *
        vel (approxZ r N (taylorDegree N) false ω) (approxZ r N (taylorDegree N) true ω) / r := by
  filter_upwards [ae_curve_deriv r N (taylorDegree N)] with ω ho
  exact (((hasDerivAt_approx_argument ho (cap_ge_one N) (logDegree N)).sub_const
    (r^2/2)).div_const r).deriv

def rem (N : ℕ) (z : ℂ) := |1-argument z/cap N|^logDegree N

theorem value_dist (r : ℝ) (hr : 1 ≤ r) (N : ℕ) (ω : Ω) :
    let T := approxZ r N (taylorDegree N) false ω
    let Y := valueAt false (target r) ω
    |logPoly r N 0 ω - f r 0 ω| ≤ (cap N + argument T) * rem N T + ‖T - Y‖ := by
  dsimp only
  rw [logPoly,f,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (zero_lt_one.trans_le hr),
    curve_zero]
  exact (div_le_self (abs_nonneg _) hr).trans
    ((abs_sub_le _ (H (approxZ r N (taylorDegree N) false ω)) _).trans
      (add_le_add (approx_argument_error (cap_ge_one N) _ _) (abs_H_sub_le ..)))

theorem ae_deriv_dist (r : ℝ) (hr : 1 ≤ r) (N : ℕ) :
    ∀ᵐ ω ∂prob, let T := approxZ r N (taylorDegree N) false ω
                 let V := approxZ r N (taylorDegree N) true ω
                 let Y := valueAt false (target r) ω
                 let U := valueAt true (target r) ω
                 |logPoly' r N ω - f' r ω| ≤ rem N T * ‖V‖ + (‖V-U‖ + ‖T-Y‖ * ‖U‖) := by
  filter_upwards [ae_logPoly_deriv r N, ae_f_deriv r] with ω hp hf
  dsimp only
  rw [logPoly',f',show deriv (fun t => logPoly r N t ω) 0 = _ from hp,hf.deriv,
    ← sub_div,abs_div,abs_of_pos (zero_lt_one.trans_le hr)]
  refine (div_le_self (abs_nonneg _) hr).trans
    ((abs_sub_le _ (vel (approxZ r N (taylorDegree N) false ω)
      (approxZ r N (taylorDegree N) true ω)) _).trans
      (add_le_add ?_ (abs_vel_sub_le_sharp ..)))
  rw [sub_mul,one_mul,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (abs_vel_le _ _) (by positivity)

end Hubbard.TraceSystem
