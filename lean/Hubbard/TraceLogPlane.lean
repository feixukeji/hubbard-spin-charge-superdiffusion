module

public import Hubbard.TraceLog
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Logarithmic observables of complex curves

The logarithm and its real directional derivative have global difference
bounds. The polynomial error is controlled on the segment joining the
expansion point to the argument, in either order.
-/

@[expose] public section
noncomputable section
namespace Hubbard.TraceLog

def argument (z : ℂ) : ℝ := 1 + ‖z‖^2

def H (z : ℂ) : ℝ := Real.log (argument z) / 2

def vel (z v : ℂ) : ℝ := (star z * v).re / argument z

theorem one_le_argument (z : ℂ) : 1 ≤ argument z :=
  le_add_of_nonneg_right (sq_nonneg _)

theorem argument_pos (z : ℂ) : 0 < argument z :=
  zero_lt_one.trans_le (one_le_argument z)

def velCoeff (z : ℂ) : ℂ := star z / (argument z : ℂ)

theorem vel_eq_re (z v : ℂ) : vel z v = (velCoeff z * v).re := by
  rw [velCoeff, div_mul_eq_mul_div, Complex.div_ofReal_re, vel]

theorem norm_velCoeff_le (z : ℂ) : ‖velCoeff z‖ ≤ 1 := by
  rw [velCoeff, norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (argument_pos z), div_le_one (argument_pos z)]
  unfold argument
  nlinarith [sq_nonneg (‖z‖ - 1)]

/-- The two cubic terms combine into a multiple of `z - w`. -/
theorem norm_velCoeff_sub_le (z w : ℂ) : ‖velCoeff z - velCoeff w‖ ≤ ‖z-w‖ := by
  have ha (u : ℂ) : (argument u : ℂ) = 1 + u * star u := by
    rw [argument, Complex.ofReal_add, Complex.ofReal_one, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have he : velCoeff z - velCoeff w =
      (star (z-w) - star z * star w * (z-w)) / ((argument z:ℂ) * argument w) := by
    have hz : (argument z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (argument_pos z).ne'
    have hw : (argument w:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (argument_pos w).ne'
    unfold velCoeff
    field_simp
    rw [ha, ha, star_sub]
    ring
  have hb : 1 + ‖z‖ * ‖w‖ ≤ argument z * argument w := by
    unfold argument
    nlinarith [sq_nonneg (‖z‖-‖w‖), mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖w‖)]
  rw [he, norm_div, norm_mul (argument z : ℂ), Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (argument_pos z), abs_of_pos (argument_pos w),
    div_le_iff₀ (mul_pos (argument_pos z) (argument_pos w))]
  refine (norm_sub_le ..).trans ?_
  rw [norm_star, norm_mul, norm_mul, norm_star, norm_star, ← one_add_mul, mul_comm ‖z-w‖]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem abs_vel_le (z v : ℂ) : |vel z v| ≤ ‖v‖ := by
  rw [vel_eq_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_velCoeff_le z)

theorem abs_vel_sub_le_sharp (z w v u : ℂ) :
    |vel z v - vel w u| ≤ ‖v-u‖ + ‖z-w‖ * ‖u‖ := by
  rw [vel_eq_re, vel_eq_re, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [show velCoeff z * v - velCoeff w * u =
    velCoeff z * (v-u) + (velCoeff z - velCoeff w) * u by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (norm_velCoeff_le z))
    (mul_le_mul_of_nonneg_right (norm_velCoeff_sub_le z w) (norm_nonneg _))

theorem abs_vel_sub_le (z w v u : ℂ) :
    |vel z v - vel w u| ≤ ‖v-u‖ + 3 * ‖z-w‖ * ‖u‖ := by
  refine (abs_vel_sub_le_sharp z w v u).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) (by norm_num))
    (norm_nonneg _)

section Curves

variable {f : ℝ → ℂ} {v : ℂ} {t K : ℝ}

theorem hasDerivAt_argument (hf : HasDerivAt f v t) :
    HasDerivAt (fun x => argument (f x)) (2 * (star (f t) * v).re) t := by
  refine (hf.norm_sq.const_add (1:ℝ)).congr_deriv ?_
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm v]
  rfl

theorem hasDerivAt_H (hf : HasDerivAt f v t) :
    HasDerivAt (fun x => H (f x)) (vel (f t) v) t := by
  refine (((hasDerivAt_argument hf).log (argument_pos (f t)).ne').div_const 2).congr_deriv ?_
  unfold vel
  ring

theorem hasDerivAt_approx_argument (hf : HasDerivAt f v t) (hK : 1 ≤ K) (d : ℕ) :
    HasDerivAt (fun x => (approx K d).eval (argument (f x)))
      ((1 - (1 - argument (f t) / K)^d) * vel (f t) v) t := by
  have ha := approx_derivative (argument_pos (f t)) (zero_lt_one.trans_le hK) d
  refine (ha.comp t (hasDerivAt_argument hf)).congr_deriv ?_
  unfold vel
  ring

end Curves

theorem abs_H_sub_le (z w : ℂ) : |H z - H w| ≤ ‖z-w‖ := by
  let g := fun t : ℝ => w + t • (z-w)
  have hg (t : ℝ) : HasDerivAt g (z-w) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (z-w)).const_add w)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (f := fun t => H (g t)) (f' := fun t => vel (g t) (z-w))
    (fun t _ => (hasDerivAt_H (hg t)).hasDerivWithinAt)
    (fun t _ => (Real.norm_eq_abs _).trans_le (abs_vel_le (g t) (z-w)))
  simpa [g, Real.norm_eq_abs] using h

section Remainder

variable {K x : ℝ}

theorem hasDerivAt_approx_error (hK : 0 < K) (hx : 0 < x) (d : ℕ) :
    HasDerivAt (fun y => (approx K d).eval y - Real.log y / 2)
      (-((1-x/K)^d) / (2*x)) x := by
  refine ((approx_derivative hx hK d).sub ((Real.hasDerivAt_log hx.ne').div_const 2)).congr_deriv ?_
  ring

theorem approx_eval_self (hK : 1 ≤ K) (d : ℕ) :
    (approx K d).eval K = Real.log K / 2 := by
  rw [approx_eval, div_self (zero_lt_one.trans_le hK).ne']
  simp

/-- The absolute remainder is controlled on either side of the expansion point. -/
theorem approx_error_segment (hK : 1 ≤ K) (hx : 1 ≤ x) (d : ℕ) :
    |(approx K d).eval x - Real.log x / 2| ≤ |1-x/K|^d / 2 * |x-K| := by
  have hp := zero_lt_one.trans_le hK
  have hy (y : ℝ) (h : y ∈ Set.uIcc K x) : 1 ≤ y := (le_inf hK hx).trans h.1
  have hb (y : ℝ) (h : y ∈ Set.uIcc K x) :
      ‖-((1-y/K)^d) / (2*y)‖ ≤ |1-x/K|^d / 2 := by
    have h₁ : |1-y/K| ≤ |1-x/K| := by
      rw [one_sub_div hp.ne', one_sub_div hp.ne', abs_div, abs_div,
        abs_sub_comm K y, abs_sub_comm K x]
      exact div_le_div_of_nonneg_right (Set.abs_sub_left_of_mem_uIcc h) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_pow, abs_of_pos (by linarith [hy y h] : 0 < 2*y)]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) h₁ _)
      (by norm_num) (by linarith [hy y h])
  have h := (convex_uIcc (𝕜 := ℝ) K x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => (approx K d).eval y - Real.log y / 2)
    (f' := fun y => -((1-y/K)^d) / (2*y))
    (fun y h => (hasDerivAt_approx_error hp (zero_lt_one.trans_le (hy y h)) d).hasDerivWithinAt)
    hb Set.left_mem_uIcc Set.right_mem_uIcc
  simpa only [approx_eval_self hK, sub_self, sub_zero, Real.norm_eq_abs] using h

theorem approx_error_global (hK : 1 ≤ K) (hx : 1 ≤ x) (d : ℕ) :
    |(approx K d).eval x - Real.log x / 2| ≤ (K+x) * |1-x/K|^d := by
  have hl : |x-K| ≤ K+x := by
    rw [abs_le]
    constructor <;> linarith
  refine (approx_error_segment hK hx d).trans ?_
  rw [mul_comm (K+x)]
  exact mul_le_mul (div_le_self (by positivity) (by norm_num)) hl (abs_nonneg _) (by positivity)

end Remainder

/-- Value error after substitution, without an upper bound on the complex input. -/
theorem approx_argument_error {K : ℝ} (hK : 1 ≤ K) (d : ℕ) (z : ℂ) :
    |(approx K d).eval (argument z) - H z| ≤
      (K + argument z) * |1 - argument z / K|^d :=
  approx_error_global hK (one_le_argument z) d

theorem approx_argument_deriv_error {K t : ℝ} {f : ℝ → ℂ} {v : ℂ}
    (hf : HasDerivAt f v t) (hK : 1 ≤ K) (d : ℕ) :
    |deriv (fun x => (approx K d).eval (argument (f x))) t - vel (f t) v| ≤
      |1 - argument (f t) / K|^d * ‖v‖ := by
  rw [(hasDerivAt_approx_argument hf hK d).deriv, sub_mul, one_mul, sub_right_comm,
    sub_self, zero_sub, abs_neg, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (abs_vel_le _ _) (by positivity)

end Hubbard.TraceLog
