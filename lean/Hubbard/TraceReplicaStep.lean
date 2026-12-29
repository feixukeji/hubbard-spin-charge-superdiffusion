module

public import Hubbard.TraceStep
public import Hubbard.TraceTensor

/-!
# The one-step matrix of replicas driven by common Gaussian increments

The drift occupies one slot. Each contraction occupies two distinct
slots, counted once in increasing order. The entrywise second-order
estimate is summed against the norms of the matrix units to give a
single operator-norm estimate for the fixed family of replicas.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceReplica
open TraceBrownian TraceTensor

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def step (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ) (N : ℕ) (x : Fin 3 → ℝ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j => affine ((1 : Matrix ι ι ℂ) i j) (D i j) (fun l => V l i j) N x

def E (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ) (N : ℕ) (ω : Ω) : Matrix ι ι ℂ :=
  P N (step D V N) ω

variable (D : Fin k → Matrix ι ι ℂ) (V : Fin k → Fin 3 → Matrix ι ι ℂ)

def gen : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  (∑ i, TraceTensor.single i (D i)) +
    ∑ i, ∑ j with i < j, ∑ l, TraceTensor.pair i j (V i l) (V j l)

def jointStep (N : ℕ) (x : Fin 3 → ℝ) :=
  tensor fun i => step (D i) (V i) N x

def meanStep (N : ℕ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  Matrix.of fun a b => ∫ x, jointStep D V N x a b ∂noiseLaw N

theorem jointStep_apply (N : ℕ) (x : Fin 3 → ℝ) (a b : Fin k → ι) :
    jointStep D V N x a b =
      F (fun i => (1 : Matrix ι ι ℂ) (a i) (b i)) (fun i => D i (a i) (b i))
        (fun i l => V i l (a i) (b i)) N x := rfl

theorem integrable_jointStep (N : ℕ) (a b : Fin k → ι) :
    Integrable (fun x => jointStep D V N x a b) (noiseLaw N) :=
  integrable_F (fun i => (1 : Matrix ι ι ℂ) (a i) (b i)) (fun i => D i (a i) (b i))
    (fun i l => V i l (a i) (b i)) N

theorem pair_apply {i j : Fin k} (hij : i ≠ j) (X Y : Matrix ι ι ℂ) (a b : Fin k → ι) :
    TraceTensor.pair i j X Y a b = X (a i) (b i) * Y (a j) (b j) *
      ∏ u ∈ (univ.erase i).erase j, (1 : Matrix ι ι ℂ) (a u) (b u) := by
  have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  rw [pair_eq_tensor hij,tensor_apply,← mul_prod_erase _ _ (mem_univ i),ite_eq_left rfl,
    ← mul_prod_erase _ _ hj,ite_eq_right hij.symm,ite_eq_left rfl,← mul_assoc]
  refine congrArg (_ * ·) (prod_congr rfl fun u hu => ?_)
  obtain ⟨huj,hui⟩ := mem_erase.mp hu
  rw [ite_eq_right (mem_erase.mp hui).1,ite_eq_right huj]

theorem gen_apply (a b : Fin k → ι) :
    gen D V a b =
      (∑ i, D i (a i) (b i) * ∏ j ∈ univ.erase i, (1 : Matrix ι ι ℂ) (a j) (b j)) +
      ∑ i, ∑ j with i < j, (∑ l, V i l (a i) (b i) * V j l (a j) (b j)) *
        ∏ u ∈ (univ.erase i).erase j, (1 : Matrix ι ι ℂ) (a u) (b u) := by
  simp only [gen,Matrix.add_apply,Matrix.sum_apply,TraceTensor.single_apply]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_)
  rw [Finset.sum_mul]
  exact sum_congr rfl fun l _ => pair_apply (ne_of_lt (mem_filter.mp hj).2) _ _ _ _

theorem meanStep_entry_error (a b : Fin k → ι) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      ‖(meanStep D V N - (1 + (N:ℂ)⁻¹ • gen D V)) a b‖ ≤ C / (N:ℝ)^2 := by
  have he : (1 : Matrix (Fin k → ι) (Fin k → ι) ℂ) a b =
      ∏ i, (1 : Matrix ι ι ℂ) (a i) (b i) :=
    congrArg (fun M => M a b) (tensor_one (ι := ι) (k := k)).symm
  simp only [Matrix.sub_apply,meanStep,Matrix.of_apply,jointStep_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,he,gen_apply]
  exact integral_F_error _ _ _

private theorem matrix_norm_le (X : Matrix ι ι ℂ) (C : ι → ι → ℝ) (r : ℝ)
    (h : ∀ i j, ‖X i j‖ ≤ C i j / r) :
    ‖X‖ ≤ (∑ i, ∑ j, C i j * ‖Matrix.single i j (1:ℂ)‖) / r := by
  rw [Matrix.matrix_eq_sum_single X]
  simp only [Finset.sum_div]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ =>
    (norm_sum_le ..).trans (sum_le_sum fun j _ => ?_))
  have he : Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℂ) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [he,norm_smul,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _)

theorem meanStep_error :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N →
      ‖meanStep D V N - (1 + (N:ℂ)⁻¹ • gen D V)‖ ≤ M / (N:ℝ)^2 := by
  choose C hC h using meanStep_entry_error D V
  refine ⟨∑ i, ∑ j, C i j * ‖Matrix.single i j (1:ℂ)‖,?_,?_⟩
  · exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (hC i j).le (norm_nonneg _)
  · intro N hN
    exact matrix_norm_le _ C _ (fun i j => h i j N hN)

end Hubbard.TraceReplica
