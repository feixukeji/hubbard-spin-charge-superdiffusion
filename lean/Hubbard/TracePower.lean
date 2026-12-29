module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euler products in a complete complex normed algebra

The comparison step is `exp (Q/n)`. Only norms of the individual
factors enter the power estimate; the perturbation need not commute
with the generator.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace
namespace Hubbard.TracePower

variable {A : Type*} [NormedRing A] [NormOneClass A]

/-- An ordered difference of powers, with a common norm bound at least one. -/
theorem pow_error {X Y : A} {r : ℝ} (hr : 1 ≤ r) (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r) (n : ℕ) :
    ‖X^n - Y^n‖ ≤ (n:ℝ) * r^n * ‖X-Y‖ := by
  have hr₀ := zero_le_one.trans hr
  induction n with
  | zero => simp
  | succ n ih =>
    have hYn : ‖Y^n‖ ≤ r^(n+1) :=
      (norm_pow_le Y n).trans ((pow_le_pow_left₀ (norm_nonneg _) hY _).trans
        (pow_le_pow_right₀ hr (Nat.le_succ n)))
    calc
      _ = ‖(X^n - Y^n) * X + Y^n * (X-Y)‖ := by
        rw [pow_succ,pow_succ,sub_mul,mul_sub,sub_add_sub_cancel]
      _ ≤ ((n:ℝ) * r^n * ‖X-Y‖) * r + r^(n+1) * ‖X-Y‖ :=
        (norm_add_le ..).trans (add_le_add (norm_mul_le_of_le ih hX)
          (norm_mul_le_of_le hYn le_rfl))
      _ = _ := by rw [Nat.cast_succ,pow_succ]; ring

variable [NormedAlgebra ℂ A] [CompleteSpace A]

theorem exp_norm_le (X : A) : ‖exp X‖ ≤ Real.exp ‖X‖ := by
  rw [Real.exp_eq_exp_ℝ]
  refine (exp_series_hasSum_exp' (𝕂 := ℂ) X).norm_le_of_bounded
    (exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖) fun i => ?_
  rw [norm_smul,norm_inv,Complex.norm_natCast,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le _ _) (by positivity)

/-- Global first-order remainder, obtained by comparing `(i+2)!` with `i!`. -/
theorem exp_remainder (X : A) : ‖exp X - (1 + X)‖ ≤ ‖X‖^2 * Real.exp ‖X‖ := by
  have ht := (hasSum_nat_add_iff' 2).mpr (exp_series_hasSum_exp' (𝕂 := ℂ) X)
  have he : (∑ i ∈ Finset.range 2, (i.factorial:ℂ)⁻¹ • X^i) = 1 + X := by
    simp [Finset.sum_range_succ]
  rw [he] at ht
  rw [Real.exp_eq_exp_ℝ]
  refine ht.norm_le_of_bounded ((exp_series_hasSum_exp' (𝕂 := ℝ) ‖X‖).mul_left (‖X‖^2))
    fun i => ?_
  rw [norm_smul,norm_inv,Complex.norm_natCast,smul_eq_mul]
  have hi : 0 < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos i
  have hfac : ((i+2).factorial:ℝ)⁻¹ ≤ (i.factorial:ℝ)⁻¹ :=
    inv_anti₀ hi (Nat.cast_le.mpr (Nat.factorial_le (by omega)))
  refine (mul_le_mul hfac (norm_pow_le X (i+2)) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

variable {n : ℕ}

omit [NormOneClass A] in
theorem step_pow (Q : A) (hn : 1 ≤ n) : exp ((n:ℂ)⁻¹ • Q) ^ n = exp Q := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  rw [← exp_nsmul,← Nat.cast_smul_eq_nsmul ℂ,smul_inv_smul₀ (by exact_mod_cast
    (show n ≠ 0 by omega) : (n:ℂ) ≠ 0)]

omit [NormOneClass A] [CompleteSpace A] in
theorem scaled_defect (X Q : A) (hn : 1 ≤ n) :
    ‖(n:ℂ) • (X-1) - Q‖ = (n:ℝ) * ‖X - (1 + (n:ℂ)⁻¹ • Q)‖ := by
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← sub_sub,← Complex.norm_natCast n,← norm_smul,smul_sub (n:ℂ) (X-1),
    smul_inv_smul₀ hn']

/-- The scaled defect controls the accumulated error uniformly on a
bounded set of scaled increments. -/
theorem euler_error (Q X : A) {K : ℝ} (hn : 1 ≤ n) (hQ : ‖Q‖ ≤ K)
    (hX : ‖(n:ℂ) • (X-1)‖ ≤ K) :
    ‖X^n - exp Q‖ ≤ Real.exp K *
      (‖(n:ℂ) • (X-1) - Q‖ + (‖Q‖^2 * Real.exp ‖Q‖) / (n:ℝ)) := by
  let q := (n:ℂ)⁻¹ • Q
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hK := (norm_nonneg _).trans hQ
  have hq : ‖q‖ = ‖Q‖ / (n:ℝ) := by
    unfold q
    rw [norm_smul,norm_inv,Complex.norm_natCast,inv_mul_eq_div]
  have hx : ‖X‖ ≤ Real.exp (K / n) := by
    rw [norm_smul,Complex.norm_natCast] at hX
    have hh : ‖X-1‖ ≤ K / (n:ℝ) := (le_div_iff₀ hn₀).mpr (by rwa [mul_comm])
    refine (norm_le_norm_sub_add X 1).trans ?_
    rw [norm_one]
    exact (add_le_add hh le_rfl).trans (Real.add_one_le_exp _)
  have hy : ‖exp q‖ ≤ Real.exp (K / n) := by
    refine (exp_norm_le q).trans (Real.exp_le_exp.mpr ?_)
    rw [hq]
    exact div_le_div_of_nonneg_right hQ hn₀.le
  have htail : (n:ℝ) * ‖(1+q) - exp q‖ ≤ ‖Q‖^2 * Real.exp ‖Q‖ / (n:ℝ) := by
    rw [norm_sub_rev]
    have hq' := hq.le.trans (div_le_self (norm_nonneg _) hn₁)
    refine (mul_le_mul_of_nonneg_left ((exp_remainder q).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr hq') (sq_nonneg _))) hn₀.le).trans_eq ?_
    rw [hq]
    field_simp
  have hs : (n:ℝ) * ‖X - exp q‖ ≤
      ‖(n:ℂ) • (X-1) - Q‖ + ‖Q‖^2 * Real.exp ‖Q‖ / (n:ℝ) := by
    rw [scaled_defect X Q hn]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub X (1+q) (exp q))
      hn₀.le).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl htail
  have hpow : (exp q)^n = exp Q := step_pow Q hn
  rw [← hpow]
  refine (pow_error (Real.one_le_exp (by positivity)) hx hy n).trans ?_
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hn₀.ne',mul_comm (n:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (Real.exp_pos K).le

/-- Euler limit for varying one-step operators in a noncommutative algebra. -/
theorem tendsto_pow (U : ℕ → A) (Q : A)
    (h : Tendsto (fun n : ℕ => (n:ℂ) • (U n - 1)) atTop (𝓝 Q)) :
    Tendsto (fun n => (U n)^n) atTop (𝓝 (exp Q)) := by
  let K := ‖Q‖ + 1
  have hK : ‖Q‖ < K := lt_add_one _
  have ht : Tendsto (fun n : ℕ => ‖Q‖^2 * Real.exp ‖Q‖ / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hs := ((tendsto_iff_norm_sub_tendsto_zero.mp h).add ht).const_mul (Real.exp K)
  rw [zero_add,mul_zero] at hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hs
  filter_upwards [eventually_ge_atTop (1:ℕ),h.norm.eventually (gt_mem_nhds hK)] with n hn hU
  exact euler_error Q (U n) hn hK.le (le_of_lt hU)

/-- A uniform reciprocal rate for all one-step errors bounded by `M/n²`. -/
theorem pow_error_rate (Q : A) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ), 1 ≤ n → ∀ X : A,
      ‖X - (1 + (n:ℂ)⁻¹ • Q)‖ ≤ M / (n:ℝ)^2 →
      ‖X^n - exp Q‖ ≤ C / (n:ℝ) := by
  let K := ‖Q‖ + M
  let T := ‖Q‖^2 * Real.exp ‖Q‖
  refine ⟨Real.exp K * (M + T + 1),by unfold T; positivity,?_⟩
  intro n hn X hX
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ := zero_lt_one.trans_le hn₁
  have hd : ‖(n:ℂ) • (X-1) - Q‖ ≤ M / (n:ℝ) := by
    rw [scaled_defect X Q hn]
    refine (mul_le_mul_of_nonneg_left hX hn₀.le).trans_eq ?_
    field_simp
  have hk : ‖(n:ℂ) • (X-1)‖ ≤ K := by
    refine (norm_le_norm_sub_add _ Q).trans ?_
    rw [show K = ‖Q‖ + M from rfl,add_comm ‖Q‖]
    exact add_le_add (hd.trans (div_le_self hM hn₁)) le_rfl
  refine (euler_error Q X hn (le_add_of_nonneg_right hM) hk).trans ?_
  rw [mul_div_assoc (Real.exp K)]
  refine mul_le_mul_of_nonneg_left ((add_le_add hd le_rfl).trans ?_) (Real.exp_pos K).le
  rw [← add_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn₀.le

end Hubbard.TracePower
