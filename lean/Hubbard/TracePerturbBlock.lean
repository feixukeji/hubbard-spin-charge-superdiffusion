module

public import Hubbard.TraceMeshSquare
public import Hubbard.TraceLimit
public import Hubbard.TraceUniformMoment
public import Mathlib.Data.Matrix.Composition

/-!
# A mesh-independent perturbation bound for Brownian Euler products

The upper right block records a scaled difference of two products in
their original order. Scaling by the reciprocal coefficient distance
keeps this block of each driver bounded. The two-replica estimate on
the larger space then bounds the difference on every positive mesh.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceReplica
open TraceBrownian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Perturb

def upper (s : ℝ) (A B : Matrix ι ι ℂ) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  Matrix.comp (Fin 2) (Fin 2) ι ι ℂ !![A, s • (B-A); 0, B]

omit [Fintype ι] in
theorem upper_one (s : ℝ) : upper s (1 : Matrix ι ι ℂ) 1 = 1 := by
  rw [upper,← Matrix.comp_one]
  apply congrArg (Matrix.comp (Fin 2) (Fin 2) ι ι ℂ)
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

omit [DecidableEq ι] in
theorem upper_mul (s : ℝ) (A B C D : Matrix ι ι ℂ) :
    upper s A B * upper s C D = upper s (A*C) (B*D) := by
  let e := Matrix.compRingEquiv (Fin 2) ι ℂ
  change e !![A, s • (B-A); 0, B] * e !![C, s • (D-C); 0, D] =
    e !![A*C, s • (B*D-A*C); 0, B*D]
  rw [← map_mul]
  apply congrArg e
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_two,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub]
  module

variable (s : ℝ) (A : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)
  (B : Matrix ι ι ℂ) (W : Fin 3 → Matrix ι ι ℂ)

omit [Fintype ι] in
theorem upper_step (N : ℕ) (x : Fin 3 → ℝ) :
    step (upper s A B) (fun l => upper s (V l) (W l)) N x =
      upper s (step A V N x) (step B W N x) := by
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  fin_cases i <;> fin_cases j <;>
    simp [step,affine,upper,Matrix.one_apply,Fin.sum_univ_three,Complex.real_smul]
  ring

private theorem upper_prod (N : ℕ) {m : ℕ} (x : Fin m → Fin 3 → ℝ) :
    (List.ofFn fun i => step (upper s A B) (fun l => upper s (V l) (W l)) N (x i)).prod =
      upper s (List.ofFn fun i => step A V N (x i)).prod
        (List.ofFn fun i => step B W N (x i)).prod := by
  induction m with
  | zero => simp [upper_one]
  | succ m ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    rw [ih,upper_step,upper_mul]

theorem upper_E (N : ℕ) (ω : Ω) :
    E (upper s A B) (fun l => upper s (V l) (W l)) N ω =
      upper s (E A V N ω) (E B W N ω) :=
  upper_prod s A V B W N (fun i => inc N i ω)

private theorem exists_norm_bound (M : ℝ) (hM : 1 ≤ M) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ (A B : Matrix ι ι ℂ) (δ : ℝ),
      ‖A‖ ≤ M → ‖B‖ ≤ M → 0 < δ → ‖B-A‖ ≤ δ → ‖upper δ⁻¹ A B‖ ≤ R := by
  let C := ∑ i : Fin 2 × ι, ∑ j : Fin 2 × ι, M * ‖Matrix.single i j (1:ℂ)‖
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro A B δ hA hB hδ hd
  have hoff : ‖δ⁻¹ • (B-A)‖ ≤ M := by
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hδ]
    exact le_trans ((inv_mul_le_iff₀ hδ).mpr (by simpa using hd) : δ⁻¹ * ‖B-A‖ ≤ 1) hM
  let X := upper δ⁻¹ A B
  have he (i j : Fin 2 × ι) : ‖X i j‖ ≤ M := by
    obtain ⟨i,a⟩ := i
    obtain ⟨j,b⟩ := j
    fin_cases i <;> fin_cases j
    · exact (TraceTensor.norm_entry_le A a b).trans hA
    · exact (TraceTensor.norm_entry_le _ a b).trans hoff
    · exact (norm_zero (E := ℂ)).le.trans (zero_le_one.trans hM)
    · exact (TraceTensor.norm_entry_le B a b).trans hB
  refine le_trans ?_ (le_max_right 1 C)
  change ‖X‖ ≤ C
  rw [Matrix.matrix_eq_sum_single X]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ =>
    (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_))
  have he' : Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [he',norm_smul]
  exact mul_le_mul_of_nonneg_right (he i j) (norm_nonneg _)

end Perturb

open Perturb
variable [Nonempty ι]

/-- On bounded coefficient sets the entrywise L² Lipschitz constant
does not depend on the number of time steps. -/
theorem uniform_lpNorm_E_sub_entry (M : ℝ) (hM : 1 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)
      (B : Matrix ι ι ℂ) (W : Fin 3 → Matrix ι ι ℂ),
      ‖A‖ ≤ M → ‖V‖ ≤ M → ‖B‖ ≤ M → ‖W‖ ≤ M →
      ∀ N : ℕ, 0 < N → ∀ i j : ι,
      lpNorm (fun ω => E B W N ω i j - E A V N ω i j) 2 prob ≤
        (‖B-A‖ + ‖W-V‖) * C := by
  obtain ⟨R,hR,hr⟩ := exists_norm_bound (ι := ι) M hM
  refine ⟨Real.sqrt (Real.exp (5*R^2+R^4)),Real.sqrt_nonneg _,?_⟩
  intro A V B W hA hV hB hW N hN i j
  let δ := ‖B-A‖ + ‖W-V‖
  rcases (show 0 ≤ δ by unfold δ; positivity).eq_or_lt with hz|hδ
  · obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (norm_nonneg (B-A))
      (norm_nonneg (W-V))).mp hz.symm
    obtain rfl := sub_eq_zero.mp (norm_eq_zero.mp h₁)
    obtain rfl := sub_eq_zero.mp (norm_eq_zero.mp h₂)
    simp
  let D' := upper δ⁻¹ A B
  let V' := fun l => upper δ⁻¹ (V l) (W l)
  have hd : ‖D'‖ ≤ R^2 :=
    (hr A B δ hA hB hδ (le_add_of_nonneg_right (norm_nonneg _))).trans
      (le_self_pow₀ hR (by decide))
  have hv (l) : ‖V' l‖ ≤ R :=
    hr _ _ δ ((norm_le_pi_norm V l).trans hV) ((norm_le_pi_norm W l).trans hW) hδ
      ((norm_le_pi_norm (W-V) l).trans (le_add_of_nonneg_left (norm_nonneg _)))
  let f := fun ω => E D' V' N ω (0,i) (1,j)
  have he : (fun ω => E B W N ω i j - E A V N ω i j) = δ • f := by
    funext ω
    dsimp only [f,D',V',Pi.smul_apply]
    rw [upper_E]
    change _ = δ • δ⁻¹ • (E B W N ω i j - E A V N ω i j)
    rw [smul_inv_smul₀ hδ.ne']
  rw [he,lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,abs_of_pos hδ]
  refine mul_le_mul_of_nonneg_left ?_ hδ.le
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness)
    (memLp_E D' V' N hN (0,i) (1,j)).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,← one_div,← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_sqrt (E_second_bound D' V' (zero_le_one.trans hR) hd hv hN _ _)

end Hubbard.TraceReplica
