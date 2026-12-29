module

public import Hubbard.TraceCouple
public import Hubbard.TraceReplica

/-!
# Two replicas on consecutive Brownian meshes

The fine slots take two ordered steps in each coarse interval. When
there is one coarse slot, its step is the sum of the two half steps
minus the identity. We integrate the resulting three tensor products
against the product law of the two half increments.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Hubbard.TraceCouple
open TraceBrownian TraceReplica TraceTensor

theorem sum_hasLaw (N : ℕ) (hN : 1 ≤ N) :
    HasLaw (fun xy : NoisePair => xy.1 + xy.2) (noiseLaw N) (law N) := by
  let i : Fin N := ⟨0, hN⟩
  have hm : Measurable (fun xy : NoisePair => xy.1 + xy.2) :=
    measurable_fst.add measurable_snd
  refine ⟨hm.aemeasurable, ?_⟩
  rw [← (paired_hasLaw N i).map_eq, Measure.map_map hm (measurable_paired N i)]
  have he : (fun xy : NoisePair => xy.1 + xy.2) ∘ paired N i = inc N i :=
    funext fun ω => (inc_eq_paired N i ω).symm
  rw [he, (inc_hasLaw N i).map_eq]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem step_add (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ) (N : ℕ)
    (x y : Fin 3 → ℝ) :
    step D V N (x + y) = step D V (2*N) x + step D V (2*N) y - 1 := by
  ext i j
  simp only [step, Matrix.of_apply, affine, Matrix.sub_apply, Matrix.add_apply, Pi.add_apply,
    Complex.ofReal_add, add_mul, Finset.sum_add_distrib, Nat.cast_mul, Nat.cast_ofNat,
    mul_inv_rev]
  ring

/-- Retain the data of fine slots, setting the drift and noise of coarse slots to zero. -/
def fineOnly {α : Type*} [Zero α] (f : Fin 2 → Bool) (A : Fin 2 → α) (i : Fin 2) : α :=
  if f i then A i else 0

variable (D : Fin 2 → Matrix ι ι ℂ) (V : Fin 2 → Fin 3 → Matrix ι ι ℂ) (f : Fin 2 → Bool)

def twoStep (N : ℕ) (xy : NoisePair) :=
  tensor fun i => factor (f i) (D i) (V i) N xy

def twoMean (N : ℕ) := mean N (twoStep D V f N)

private theorem fine_jointStep (N : ℕ) (x : Fin 3 → ℝ) :
    jointStep (fineOnly f D) (fineOnly f V) N x =
      tensor (fun i => if f i then step (D i) (V i) N x else 1) := by
  apply congrArg tensor
  funext i
  cases h : f i
  · ext a b
    simp [fineOnly, h, step, affine]
  · simp [fineOnly, h]

private theorem tensor_split (hf : f 0 = true ∨ f 1 = true) (X Y : Fin 2 → Matrix ι ι ℂ) :
    tensor (fun i => if f i then X i * Y i else X i + Y i - 1) =
      tensor X * tensor (fun i => if f i then Y i else 1) +
      tensor (fun i => if f i then X i else 1) * tensor Y -
      tensor (fun i => if f i then X i else 1) * tensor (fun i => if f i then Y i else 1) := by
  rw [← tensor_mul, ← tensor_mul, ← tensor_mul]
  ext a b
  simp only [Matrix.sub_apply, Matrix.add_apply, tensor_apply, Fin.prod_univ_two]
  rcases hf with h | h
  · cases f 1 <;> simp [h]
    ring
  · cases f 0 <;> simp [h]
    ring

theorem twoStep_split (hf : f 0 = true ∨ f 1 = true) (N : ℕ) (xy : NoisePair) :
    twoStep D V f N xy =
      jointStep D V (2*N) xy.1 * jointStep (fineOnly f D) (fineOnly f V) (2*N) xy.2 +
      jointStep (fineOnly f D) (fineOnly f V) (2*N) xy.1 * jointStep D V (2*N) xy.2 -
      jointStep (fineOnly f D) (fineOnly f V) (2*N) xy.1 *
        jointStep (fineOnly f D) (fineOnly f V) (2*N) xy.2 := by
  simp only [twoStep, factor, step_add, fine_jointStep]
  exact tensor_split f hf (fun i => step (D i) (V i) (2*N) xy.1)
    (fun i => step (D i) (V i) (2*N) xy.2)

private theorem product_mean (D' : Fin 2 → Matrix ι ι ℂ)
    (V' : Fin 2 → Fin 3 → Matrix ι ι ℂ) (N : ℕ) (a b : Fin 2 → ι) :
    Integrable (fun xy => (jointStep D V (2*N) xy.1 * jointStep D' V' (2*N) xy.2) a b)
      (law N) ∧
    (∫ xy, (jointStep D V (2*N) xy.1 * jointStep D' V' (2*N) xy.2) a b ∂law N) =
      (meanStep D V (2*N) * meanStep D' V' (2*N)) a b := by
  have hi (c : Fin 2 → ι) := (integrable_jointStep D V (2*N) a c).mul_prod
    (integrable_jointStep D' V' (2*N) c b)
  simp only [Matrix.mul_apply, law]
  refine ⟨integrable_finsetSum _ (fun c _ => hi c), ?_⟩
  rw [integral_finsetSum _ (fun c _ => hi c)]
  exact Finset.sum_congr rfl fun c _ =>
    integral_prod_mul (fun x => jointStep D V (2*N) x a c) (fun y => jointStep D' V' (2*N) y c b)

private theorem split_mean_entry (hf : f 0 = true ∨ f 1 = true) (N : ℕ) (a b : Fin 2 → ι) :
    Integrable (fun xy => twoStep D V f N xy a b) (law N) ∧
    (∫ xy, twoStep D V f N xy a b ∂law N) =
      let M := meanStep D V (2*N)
      let S := meanStep (fineOnly f D) (fineOnly f V) (2*N)
      (M*S + S*M - S*S) a b := by
  obtain ⟨h₁, e₁⟩ := product_mean D V (fineOnly f D) (fineOnly f V) N a b
  obtain ⟨h₂, e₂⟩ := product_mean (fineOnly f D) (fineOnly f V) D V N a b
  obtain ⟨h₃, e₃⟩ := product_mean (fineOnly f D) (fineOnly f V) (fineOnly f D) (fineOnly f V) N a b
  simp only [twoStep_split D V f hf, Matrix.sub_apply, Matrix.add_apply]
  refine ⟨(h₁.add h₂).sub h₃, ?_⟩
  rw [integral_sub (h₁.fun_add h₂) h₃, integral_add h₁ h₂, e₁, e₂, e₃]

private theorem coarse_mean_entry (hf : ¬(f 0 = true ∨ f 1 = true)) (N : ℕ) (hN : 1 ≤ N)
    (a b : Fin 2 → ι) :
    Integrable (fun xy => twoStep D V f N xy a b) (law N) ∧
    (∫ xy, twoStep D V f N xy a b ∂law N) = meanStep D V N a b := by
  have h (i : Fin 2) : f i ≠ true := by
    fin_cases i
    · exact fun h => hf (.inl h)
    · exact fun h => hf (.inr h)
  have hi := integrable_jointStep D V N a b
  simp only [twoStep, factor, ite_eq_right (h _)]
  exact ⟨(sum_hasLaw N hN).integrable_comp hi, (sum_hasLaw N hN).integral_comp hi.aestronglyMeasurable⟩

theorem integrable_twoStep (N : ℕ) (hN : 1 ≤ N) (a b : Fin 2 → ι) :
    Integrable (fun xy => twoStep D V f N xy a b) (law N) := by
  by_cases hf : f 0 = true ∨ f 1 = true
  · exact (split_mean_entry D V f hf N a b).1
  · exact (coarse_mean_entry D V f hf N hN a b).1

/-- With two fine slots `S = M`; with one fine slot `S` acts only on that slot. -/
theorem twoMean_split (hf : f 0 = true ∨ f 1 = true) (N : ℕ) :
    twoMean D V f N =
      let M := meanStep D V (2*N)
      let S := meanStep (fineOnly f D) (fineOnly f V) (2*N)
      M*S + S*M - S*S :=
  Matrix.ext fun a b => (split_mean_entry D V f hf N a b).2

theorem twoMean_coarse (hf : ¬(f 0 = true ∨ f 1 = true)) (N : ℕ) (hN : 1 ≤ N) :
    twoMean D V f N = meanStep D V N :=
  Matrix.ext fun a b => (coarse_mean_entry D V f hf N hN a b).2

end Hubbard.TraceCouple
