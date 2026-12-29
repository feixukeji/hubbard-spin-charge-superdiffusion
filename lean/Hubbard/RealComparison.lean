module

public import Hubbard.FiniteDynamics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Ring

/-!
# Real-time comparison of two finite Hamiltonians

The derivative of the interaction picture is a conjugate of the difference
commutator. Integrating a monomial majorant on the unit interval produces
the next factorial in the one-dimensional locality estimate.
-/

@[expose] public section
noncomputable section

open NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Thermal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (H K X : Matrix ι ι ℂ)

theorem norm_evolve_eq (hK : star K = K) (t : ℝ) : ‖evolve t K X‖ = ‖X‖ := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  let Y := (Complex.I * (t : ℂ)) • K
  have hY : star Y = -Y := by simp [Y, star_smul, hK]
  have hp : exp Y ∈ unitary (Matrix ι ι ℂ) := exp_mem_unitary_of_mem_skewAdjoint hY
  have hm : exp (-Y) ∈ unitary (Matrix ι ι ℂ) := by
    apply exp_mem_unitary_of_mem_skewAdjoint
    change star (-Y) = -(-Y)
    rw [star_neg, hY]
  rw [evolve, neg_mul, neg_smul, CStarRing.norm_mul_mem_unitary _ hm,
    CStarRing.norm_mem_unitary_mul _ hp]

theorem norm_evolve_sub_eq (hK : star K = K) (Y : Matrix ι ι ℂ) (t : ℝ) :
    ‖evolve t K X - evolve t K Y‖ = ‖X-Y‖ := by
  simpa only [evolve, mul_sub, sub_mul] using norm_evolve_eq K (X-Y) hK t

private theorem deriv_evolveR (u : ℝ) :
    HasDerivAt (fun s => evolveR s H X)
      (Complex.I • (H * evolveR u H X - evolveR u H X * H)) u := by
  have h := ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H) u).mul_const X).mul
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Complex.I • H) u)
  refine h.congr_deriv ?_
  simp only [evolveR, neg_smul, mul_neg, smul_mul_assoc, mul_smul_comm, mul_assoc,
    smul_add, smul_neg, sub_eq_add_neg]

/-- The interaction-picture derivative, with the initial observable subtracted. -/
theorem deriv_comparison (u : ℝ) :
    HasDerivAt (fun s => evolve (-s) K (evolve s H X) - X)
      (evolve (-u) K (Complex.I •
        ((H-K) * evolve u H X - evolve u H X * (H-K)))) u := by
  have h := (((hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Complex.I • K) u).mul
    (deriv_evolveR H X u)).mul
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • K) u)).sub_const X
  simp only [← evolveR_eq_evolve, evolveR, neg_smul, smul_neg, neg_neg]
  simp only [evolveR, neg_smul, smul_neg] at h
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply, mul_sub, sub_mul, add_mul, neg_mul, mul_neg, smul_mul_assoc,
    mul_smul_comm, mul_assoc, smul_sub]
  abel

/-- One Duhamel step. No sign restriction is placed on the final time. -/
theorem evolve_sub_pow_le (hK : star K = K) (r : ℕ) (C : ℝ)
    (hc : ∀ u : ℝ, ‖(H-K) * evolve u H X - evolve u H X * (H-K)‖ ≤ C * |u| ^ r)
    (t : ℝ) :
    ‖evolve t K X - evolve t H X‖ ≤ C * |t| ^ (r+1) / (r+1 : ℝ) := by
  let f (s : ℝ) := evolve (-(s*t)) K (evolve (s*t) H X) - X
  let D (s : ℝ) := (H-K) * evolve (s*t) H X - evolve (s*t) H X * (H-K)
  let f' (s : ℝ) := t • evolve (-(s*t)) K (Complex.I • D s)
  have hf (s : ℝ) : HasDerivAt f (f' s) s := by
    have hu : HasDerivAt (fun x : ℝ => x*t) t s := by
      simpa using (hasDerivAt_id' s).mul_const t
    exact (deriv_comparison H K X (s*t)).scomp s hu
  let B (s : ℝ) := C * |t| ^ (r+1) / (r+1 : ℝ) * s ^ (r+1)
  have hb (s : ℝ) : HasDerivAt B (C * |t| ^ (r+1) * s^r) s := by
    refine ((hasDerivAt_pow (r+1) s).const_mul (C * |t| ^ (r+1) / (r+1 : ℝ))).congr_deriv ?_
    rw [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
  have h0 : ‖f 0‖ ≤ B 0 := by simp [f, B, evolve_zero]
  have hbound (s : ℝ) (hs : s ∈ Set.Ico (0 : ℝ) 1) : ‖f' s‖ ≤ C * |t| ^ (r+1) * s^r := by
    dsimp only [f']
    rw [norm_smul, Real.norm_eq_abs, norm_evolve_eq _ _ hK,
      norm_smul, Complex.norm_I, one_mul]
    refine (mul_le_mul_of_nonneg_left (hc (s*t)) (abs_nonneg _)).trans_eq ?_
    rw [abs_mul, abs_of_nonneg hs.1, mul_pow, pow_succ]
    ring
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := 0) (b := 1) (fun s _ => (hf s).continuousAt.continuousWithinAt)
    (fun s _ => (hf s).hasDerivWithinAt) h0 hb hbound (Set.right_mem_Icc.mpr zero_le_one)
  simp only [f, B, one_mul, one_pow, mul_one] at h1
  rw [norm_sub_rev, ← norm_evolve_sub_eq K _ hK _ (-t), evolve_neg]
  exact h1

/-- The monomial bound in the normalization used by the spatial recursion. -/
theorem evolve_sub_factorial_le (hK : star K = K) (r : ℕ) (v : ℝ)
    (hc : ∀ u : ℝ, ‖(H-K) * evolve u H X - evolve u H X * (H-K)‖ ≤
      v * (‖X‖ * ((v * |u|) ^ r / r.factorial))) (t : ℝ) :
    ‖evolve t K X - evolve t H X‖ ≤
      ‖X‖ * ((v * |t|) ^ (r+1) / (r+1).factorial) := by
  refine (evolve_sub_pow_le H K X hK r (v * ‖X‖ * v^r / r.factorial)
    (fun u => (hc u).trans_eq ?_) t).trans_eq ?_
  · rw [mul_pow]
    ring
  · rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem factorial_bound_exp (v : ℝ) (hv : 0 ≤ v) (t : ℝ) (r : ℕ) :
    (v * |t|) ^ r / r.factorial ≤ Real.exp (v * Real.exp 1 * |t| - r) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _),
    show Real.exp (r:ℝ) = Real.exp 1 ^ r by simp, div_mul_eq_mul_div,
    ← mul_pow, mul_right_comm v]
  exact Real.pow_div_factorial_le_exp _ (by positivity) r

end Hubbard.Thermal
