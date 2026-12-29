module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial approximation of the logarithm of an interpolated trace

If the interpolant is `Z = ∑ cᵢ yᵢ`, set `x = 1 + |Z|²` and take any
`K ≥ x`. Expanding in powers of `1 - x/K` gives an explicit error for
the value and a relative error for the drift derivative, even at `x = K`.
The construction uses one real polynomial independently of the number of nodes.
-/

@[expose] public section
noncomputable section
namespace Hubbard.TraceLog
open Polynomial Finset

def approx (K : ℝ) (n : ℕ) : ℝ[X] :=
  C (Real.log K / 2) - ∑ i ∈ range n,
    C (1 / ((i+1:ℝ)*2)) * (1 - C K⁻¹ * X)^(i+1)

theorem approx_degree (K : ℝ) (n : ℕ) : (approx K n).natDegree ≤ n := by
  unfold approx
  refine natDegree_sub_le .. |>.trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
  refine (natDegree_mul_le.trans ?_)
  rw [natDegree_C,zero_add]
  refine natDegree_pow_le.trans ?_
  have h : (1 - C K⁻¹ * X).natDegree ≤ 1 :=
    (natDegree_sub_le ..).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  simpa using Nat.mul_le_mul (show i+1 ≤ n from mem_range.mp hi) h

theorem approx_eval (K x : ℝ) (n : ℕ) :
    (approx K n).eval x =
      (Real.log K - ∑ i ∈ range n, (1 - x / K)^(i+1) / ((i:ℝ)+1)) / 2 := by
  rw [approx,eval_sub,eval_C,eval_finsetSum,sub_div,Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,eval_pow,eval_sub,eval_one,eval_mul,eval_C,eval_X,← div_eq_inv_mul]
  rw [← div_mul_eq_div_div,one_div,inv_mul_eq_div]

variable {x K : ℝ}

private theorem remainder_pow (hx : 1 ≤ x) (hk : x ≤ K) (n : ℕ) :
    (1-x/K)^n ≤ Real.exp (-(n:ℝ)/K) := by
  have hp := zero_lt_one.trans_le (hx.trans hk)
  have hz := sub_nonneg.mpr ((div_le_one hp).mpr hk)
  have hu : 1-x/K ≤ Real.exp (-1/K) := by
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(1/K)),div_le_div_of_nonneg_right hx hp.le]
  refine (pow_le_pow_left₀ hz hu n).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem value_error (hx : 1 ≤ x) (hk : x ≤ K) (n : ℕ) :
    |(approx K n).eval x - Real.log x / 2| ≤ K * Real.exp (-(n:ℝ)/K) / 2 := by
  have hp := zero_lt_one.trans_le hx
  have hK := hp.trans_le hk
  have hz := sub_nonneg.mpr ((div_le_one hK).mpr hk)
  have hu : 1-x/K < 1 := sub_lt_self _ (div_pos hp hK)
  have h := Real.abs_log_sub_add_sum_range_le ((abs_of_nonneg hz).trans_lt hu) n
  rw [sub_sub_cancel,Real.log_div hp.ne' hK.ne',abs_of_nonneg hz,sub_sub_cancel] at h
  rw [approx_eval,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  rw [show Real.log K - (∑ i ∈ range n, (1-x/K)^(i+1)/((i:ℝ)+1)) - Real.log x =
      -((∑ i ∈ range n, (1-x/K)^(i+1)/((i:ℝ)+1)) + (Real.log x - Real.log K)) by ring,
    abs_neg]
  refine h.trans ?_
  rw [div_le_iff₀ (div_pos hp hK)]
  have h' := (pow_le_pow_of_le_one hz hu.le (Nat.le_succ n)).trans (remainder_pow hx hk n)
  refine (h'.trans (le_mul_of_one_le_right (Real.exp_pos _).le hx)).trans_eq ?_
  field_simp

theorem approx_derivative (hx : 0 < x) (hK : 0 < K) (n : ℕ) :
    HasDerivAt (fun y => (approx K n).eval y) ((1-(1-x/K)^n)/(2*x)) x := by
  simp_rw [approx_eval]
  let y := 1-x/K
  have hy : y ≠ 1 := (sub_lt_self 1 (div_pos hx hK)).ne
  have hf : HasDerivAt (fun z : ℝ => 1-z/K) (-(1/K)) x :=
    ((hasDerivAt_id' x).div_const K).const_sub _
  have hs : HasDerivAt (fun z : ℝ =>
      ∑ i ∈ range n, (1-z/K)^(i+1) / ((i:ℝ)+1))
      (∑ i ∈ range n, y^i * (-(1/K))) x := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    refine ((hf.pow (i+1)).div_const ((i:ℝ)+1)).congr_deriv ?_
    rw [Nat.cast_succ,Nat.add_sub_cancel]
    change ((i:ℝ)+1) * y^i * _ / _ = _
    field_simp
  refine ((hs.const_sub (Real.log K)).div_const 2).congr_deriv ?_
  rw [← Finset.sum_mul,geom_sum_eq hy]
  unfold y
  rw [sub_right_comm,sub_self,zero_sub]
  field_simp
  ring

/-- The relative derivative estimate holds for arbitrary real parameter
curves. In particular one may use the squared modulus of an interpolant. -/
theorem drift_error {f : ℝ → ℝ} {t v : ℝ} (hf : HasDerivAt f v t)
    (hx : 1 ≤ f t) (hk : f t ≤ K) (n : ℕ) :
    |deriv (fun s => (approx K n).eval (f s)) t -
      deriv (fun s => Real.log (f s) / 2) t| ≤ Real.exp (-(n:ℝ)/K) * |v| / 2 := by
  have hp := zero_lt_one.trans_le hx
  have hK := hp.trans_le hk
  have hd := ((approx_derivative hp hK n).comp t hf).deriv
  simp only [Function.comp_def] at hd
  rw [hd,((hf.log hp.ne').div_const 2).deriv]
  rw [show (1-(1-f t/K)^n)/(2*f t)*v-v/f t/2 = -((1-f t/K)^n*v/(f t))/2 by ring,
    abs_div,abs_neg,abs_div,abs_mul,abs_of_pos hp,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one hK).mpr hk)) _)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact (div_le_self (by have := sub_nonneg.mpr ((div_le_one hK).mpr hk); positivity) hx).trans
    (mul_le_mul_of_nonneg_right (remainder_pow hx hk _) (abs_nonneg _))

/-- With `K ≤ exp L` and `L ≥ 1` a single polynomial of degree at most
`exp (4L)` works throughout `[1,K]`, including for moving arguments. -/
theorem uniform_approximation {L : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hk : K ≤ Real.exp L) :
    ∃ P : ℝ[X], (P.natDegree : ℝ) ≤ Real.exp (4*L) ∧
      (∀ y ∈ Set.Icc 1 K, |P.eval y - Real.log y / 2| ≤ Real.exp (-L)) ∧
      ∀ (f : ℝ → ℝ) (t v : ℝ), HasDerivAt f v t → f t ∈ Set.Icc 1 K →
        |deriv (fun s => P.eval (f s)) t - deriv (fun s => Real.log (f s) / 2) t| ≤
          Real.exp (-2*L) * |v| := by
  have hL₀ := zero_lt_one.trans_le hL
  have hK₀ := zero_lt_one.trans_le hK
  let n := ⌈2 * L * K⌉₊
  have he : Real.exp (-(n:ℝ)/K) ≤ Real.exp (-2*L) :=
    Real.exp_le_exp.mpr ((div_le_iff₀ hK₀).mpr (by linarith [show 2*L*K ≤ (n:ℝ) from Nat.le_ceil _]))
  refine ⟨approx K n,?_,?_,?_⟩
  · have ha : 2*L*K ≤ Real.exp (3*L) := by
      have h₂ : 2 ≤ Real.exp L := by linarith [Real.add_one_le_exp L]
      rw [show 3*L = L+L+L by ring,Real.exp_add,Real.exp_add]
      exact mul_le_mul (mul_le_mul h₂ (by linarith [Real.add_one_le_exp L]) hL₀.le
        (Real.exp_pos _).le) hk hK₀.le (by positivity)
    refine (Nat.cast_le.mpr (approx_degree K n)).trans ?_
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*L*K)).le.trans ?_
    rw [show 4*L = 3*L+L by ring,Real.exp_add]
    have h₃ := Real.add_one_le_exp (3*L)
    nlinarith [Real.add_one_le_exp L]
  · intro y hy
    refine (value_error hy.1 hy.2 n).trans ?_
    have h : K * Real.exp (-(n:ℝ)/K) ≤ Real.exp (-L) :=
      (mul_le_mul hk he (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add]; congr 1; ring)
    linarith [Real.exp_pos (-L)]
  · intro f t v hf hy
    exact (drift_error hf hy.1 hy.2 n).trans ((div_le_self (by positivity) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right he (abs_nonneg _)))

end Hubbard.TraceLog
