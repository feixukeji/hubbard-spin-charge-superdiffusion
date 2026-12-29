module

public import Hubbard.TraceSolution
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Operator-norm moments and the mean of the matrix-valued solution

Expansion in matrix units converts the scalar replica estimates into
bounds on the Bochner Lᵖ norm. The single replica identifies the mean
after application of each continuous matrix entry functional.
-/

@[expose] public section
noncomputable section
open MeasureTheory NormedSpace Finset
open scoped Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceReplica
open TraceBrownian TraceTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrix_memLp_lpNorm_le (F : Ω → Matrix ι ι ℂ) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : ∀ i j, MemLp (fun ω => F ω i j) p prob) :
    MemLp F p prob ∧ lpNorm F p prob ≤
      ∑ i, ∑ j, ‖Matrix.single i j (1:ℂ)‖ * lpNorm (fun ω => F ω i j) p prob := by
  let U := fun (i j : ι) (ω : Ω) => F ω i j • Matrix.single i j (1:ℂ)
  have hu (i j : ι) : MemLp (U i j) p prob :=
    (hf i j).smul (memLp_const (p := ∞) (Matrix.single i j (1:ℂ)))
  have hrow (i : ι) : MemLp (∑ j, U i j) p prob :=
    memLp_finsetSum' _ fun j _ => hu i j
  have he : F = ∑ i, ∑ j, U i j := by
    funext ω
    simp only [Finset.sum_apply, U, Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.matrix_eq_sum_single (F ω)
  constructor
  · rw [he]
    exact memLp_finsetSum' _ fun i _ => hrow i
  · calc
      lpNorm F p prob = lpNorm (∑ i, ∑ j, U i j) p prob := congrArg (fun g => lpNorm g p prob) he
      _ ≤ _ := by
        refine (lpNorm_sum_le (fun i _ => hrow i) hp).trans (sum_le_sum fun i _ => ?_)
        refine (lpNorm_sum_le (fun j _ => hu i j) hp).trans (sum_le_sum fun j _ => ?_)
        let A := Matrix.single i j (1:ℂ)
        have hm := (hf i j).norm.const_smul ‖A‖
        refine (lpNorm_mono_real hm (fun ω => ?_)).trans_eq ?_
        · change ‖F ω i j • A‖ ≤ ‖A‖ * ‖F ω i j‖
          rw [norm_smul, mul_comm]
        · rw [lpNorm_const_smul, coe_nnNorm, norm_norm,
            lpNorm_norm (hf i j).aestronglyMeasurable]

variable [Nonempty ι]

/-- A uniform bound in the Hilbert space operator norm for bounded coefficients. -/
theorem uniform_lpNorm_solution (M : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C > (0:ℝ), ∀ (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ),
      ‖D‖ ≤ M → (∀ a, ‖V a‖ ≤ M) →
      MemLp (solution D V) (↑(2*k:ℕ) : ℝ≥0∞) prob ∧
      lpNorm (solution D V) (↑(2*k:ℕ) : ℝ≥0∞) prob ≤ C := by
  let R := |M| + 1
  let B := Real.exp (8 * ((k:ℝ)+1)^2 * R^2) ^ (((2*k:ℕ):ℝ)⁻¹)
  let S := ∑ i : ι, ∑ j : ι, ‖Matrix.single i j (1:ℂ)‖ * B
  refine ⟨|S| + 1, by positivity, fun D V hD hV => ?_⟩
  have hn : 0 < 2*k := by omega
  have hp : 1 ≤ (↑(2*k:ℕ) : ℝ≥0∞) := by exact_mod_cast hn
  have hR : 1 ≤ R := le_add_of_nonneg_left (abs_nonneg _)
  have hM : M ≤ R := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  have hb (i j : ι) :
      lpNorm (fun ω => solution D V ω i j) (↑(2*k:ℕ) : ℝ≥0∞) prob ≤ B := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (Nat.cast_ne_zero.mpr hn.ne') (by finiteness)
      (memLp_solution_even D V i j k).aestronglyMeasurable, ENNReal.toReal_natCast]
    simp only [Real.rpow_natCast]
    exact Real.rpow_le_rpow (integral_nonneg fun _ => by positivity)
      (integral_norm_solution_pow_le D V i j k R (zero_le_one.trans hR)
        ((hD.trans hM).trans (le_self_pow₀ hR (by decide : 2 ≠ 0))) (fun a => (hV a).trans hM))
      (by positivity)
  obtain ⟨hm, h⟩ := matrix_memLp_lpNorm_le (solution D V) hp
    (fun i j => memLp_solution_even D V i j k)
  refine ⟨hm, h.trans (le_trans ?_ ((le_abs_self S).trans (le_add_of_nonneg_right zero_le_one)))⟩
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hb i j) (norm_nonneg _)

variable (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)

theorem memLp_solution_matrix (k : ℕ) (hk : 1 ≤ k) :
    MemLp (solution D V) (↑(2*k:ℕ) : ℝ≥0∞) prob :=
  (matrix_memLp_lpNorm_le (solution D V) (by exact_mod_cast (show 1 ≤ 2*k by omega))
    (fun i j => memLp_solution_even D V i j k)).1

theorem memLp_solution_matrix_two : MemLp (solution D V) 2 prob :=
  (matrix_memLp_lpNorm_le (solution D V) (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (memLp_solution D V)).1

theorem integrable_solution : Integrable (solution D V) prob :=
  (memLp_solution_matrix_two D V).integrable (by norm_num)

theorem integral_solution_entry (i j : ι) :
    (∫ ω, solution D V ω i j ∂prob) = exp D i j := by
  let e := singleHom (ι := ι) (0 : Fin 1)
  have hc : Continuous e := by
    change Continuous (TraceTensor.single (ι := ι) (0 : Fin 1))
    apply continuous_matrix
    intro a b
    simp only [single_apply]
    exact (continuous_id.matrix_elem _ _).mul continuous_const
  have hg : gen (fun _ : Fin 1 => D) (fun _ => V) = e D := by
    change _ = TraceTensor.single (0 : Fin 1) D
    simp [gen, sum_filter]
  have h := integral_prod_solution (fun _ : Fin 1 => D) (fun _ => V)
    (fun _ => i) (fun _ => j)
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  let _ : NormedAlgebra ℚ (Matrix (Fin 1 → ι) (Fin 1 → ι) ℂ) := .restrictScalars ℚ ℂ _
  rw [hg, ← map_exp e hc] at h
  have he : univ.erase (0 : Fin 1) = ∅ := by simp
  simpa only [Fin.prod_univ_one, e, singleHom, StarAlgHom.coe_mk, single_apply,
    he, prod_empty, mul_one] using h

/-- Bochner expectation of the entire random matrix. -/
theorem integral_solution : (∫ ω, solution D V ω ∂prob) = exp D := by
  apply Matrix.ext
  intro i j
  let L := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact (L.integral_comp_comm (integrable_solution D V)).symm.trans (integral_solution_entry D V i j)

end Hubbard.TraceReplica
