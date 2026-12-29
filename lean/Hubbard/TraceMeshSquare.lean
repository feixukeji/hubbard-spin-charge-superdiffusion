module

public import Hubbard.TraceHigh
public import Hubbard.TraceSpectral

/-!
# Dimension-independent second moments on each Euler mesh

In two slots the expansion of a mean step terminates after the term with
both drifts. Its norm controls the coefficients on all finite meshes
simultaneously, including growing truncation levels.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
namespace Hubbard.TraceReplica
open TraceBrownian TraceTensor

theorem affine_two (a d : Fin 2 → ℂ) (v : Fin 2 → Fin 3 → ℂ) (N : ℕ) :
    (∫ x, F a d v N x ∂noiseLaw N) =
      (a 0 + (N:ℂ)⁻¹ * d 0) * (a 1 + (N:ℂ)⁻¹ * d 1) +
      (N:ℂ)⁻¹ * ∑ l, v 0 l * v 1 l := by
  have hs : (univ : Finset (Fin 2)).powerset = {∅,{0},{1},univ} := by decide
  have hu : (univ : Finset (Fin 2)) = {0,1} := by decide
  have h₀ := Step.moment_odd v ({0} : Finset (Fin 2)) (by simp)
  have h₁ := Step.moment_odd v ({1} : Finset (Fin 2)) (by simp)
  have h₂ := Step.moment_even v univ (m := 1) (by simp) N
  have hm := Step.scaled_moment N _ (Real.sq_sqrt (by positivity : (0:ℝ) ≤ 1/N)) v
  rw [Step.integral_F_sum,hs,sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton,hm {0},hm {1},h₀,h₁,h₂,sdiff_self,sdiff_empty,
    Fin.prod_univ_two,hu,Step.moment_pair v (by decide : (0:Fin 2) ≠ 1)]
  simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : Fin 2 → Matrix ι ι ℂ) (V : Fin 2 → Fin 3 → Matrix ι ι ℂ)

theorem meanStep_two (N : ℕ) :
    meanStep D V N = 1 + (N:ℂ)⁻¹ • gen D V + ((N:ℂ)⁻¹)^2 • tensor D := by
  apply Matrix.ext
  intro a b
  have he : (1 : Matrix (Fin 2 → ι) (Fin 2 → ι) ℂ) a b =
      ∏ i, (1 : Matrix ι ι ℂ) (a i) (b i) :=
    congrArg (fun M => M a b) (tensor_one (ι := ι) (k := 2)).symm
  have h₀ : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have h₁ : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  simp only [meanStep,Matrix.of_apply,jointStep_apply,affine_two,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,he,gen_apply,tensor_apply,Fin.prod_univ_two,
    Fin.sum_univ_two,sum_filter,h₀,h₁,prod_singleton]
  simp
  ring

variable [Nonempty ι] {R : ℝ}

theorem meanStep_two_power (hR : 0 ≤ R) (hd : ∀ i, ‖D i‖ ≤ R^2)
    (hv : ∀ i l, ‖V i l‖ ≤ R) {N : ℕ} (hN : 0 < N) :
    ‖meanStep D V N ^ N‖ ≤ Real.exp (5*R^2+R^4) := by
  have hg : ‖gen D V‖ ≤ 5*R^2 := (norm_gen_le D V hR hd hv).trans_eq (by norm_num)
  have ht : ‖tensor D‖ ≤ R^4 := by
    refine (norm_tensor_le D).trans ?_
    rw [Fin.prod_univ_two]
    exact (mul_le_mul (hd 0) (hd 1) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hi : (N:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN'
  have hs : ‖meanStep D V N‖ ≤ Real.exp ((5*R^2+R^4)/N) := by
    rw [meanStep_two]
    refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
    rw [norm_one,norm_smul,norm_smul,norm_pow,norm_inv,Complex.norm_natCast]
    have hn : (N:ℝ)⁻¹^2 ≤ (N:ℝ)⁻¹ := by nlinarith [inv_nonneg.mpr (zero_le_one.trans hN')]
    refine (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity)))
      (mul_le_mul hn ht (norm_nonneg _) (by positivity))).trans ?_
    rw [div_eq_inv_mul]
    linarith [Real.add_one_le_exp ((N:ℝ)⁻¹ * (5*R^2+R^4))]
  refine (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) hs N).trans_eq ?_)
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]

theorem E_second_bound (A : Matrix ι ι ℂ) (W : Fin 3 → Matrix ι ι ℂ)
    (hR : 0 ≤ R) (hd : ‖A‖ ≤ R^2) (hv : ∀ i, ‖W i‖ ≤ R)
    {N : ℕ} (hN : 0 < N) (a b : ι) :
    (∫ ω, ‖E A W N ω a b‖^2 ∂prob) ≤ Real.exp (5*R^2+R^4) := by
  let D' := ![A,A.map conj]
  let V' := ![W,fun l => (W l).map conj]
  have h := integral_prod_E D' V' N (fun _ => a) (fun _ => b)
  simp only [D',V',Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,E_conj,
    Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal] at h
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs,← Complex.norm_real,h]
  refine (norm_entry_le _ _ _).trans (meanStep_two_power D' V' hR ?_ ?_ hN)
  · intro i; fin_cases i <;> simpa [D',norm_map_conj] using hd
  · intro i l; fin_cases i <;> simpa [V',norm_map_conj] using hv l

end Hubbard.TraceReplica
