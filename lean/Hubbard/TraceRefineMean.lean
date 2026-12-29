module

public import Hubbard.TraceRefineGrid

/-!
# Mixed coarse and fine moments for a fixed subdivision

For the first increment in a block, write `X` for the joint step and
`Y` for the step acting only on the fine slots. The coarse step adds
its increments, so the mixed mean satisfies the recursion
`T (r+1) = X * Y^r + Y * T r - Y * Y^r` with the steps replaced by their
means. In particular no commutation of the two means is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Hubbard.TraceReplica.Refine
open TraceBrownian TraceTensor
open TraceCouple (fineOnly)

section Integration

variable {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β}

def HasMean (μ : Measure α) (F : α → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) : Prop :=
  ∀ a b, Integrable (fun x => F x a b) μ ∧ (∫ x, F x a b ∂μ) = A a b

variable {F G H : α → Matrix ι ι ℂ} {A B C : Matrix ι ι ℂ}

theorem HasMean.one [IsProbabilityMeasure μ] [DecidableEq ι] :
    HasMean μ (fun _ => (1 : Matrix ι ι ℂ)) 1 :=
  fun _ _ => ⟨integrable_const _, by simp⟩

theorem HasMean.comp {X : β → α} (h : HasMean μ F A) (hx : HasLaw X μ ν) :
    HasMean ν (fun x => F (X x)) A := by
  intro a b
  obtain ⟨hi, he⟩ := h a b
  exact ⟨hx.integrable_comp hi, (hx.integral_comp hi.aestronglyMeasurable).trans he⟩

theorem HasMean.add_sub (hf : HasMean μ F A) (hg : HasMean μ G B) (hh : HasMean μ H C) :
    HasMean μ (fun x => F x + G x - H x) (A+B-C) := by
  intro a b
  obtain ⟨hi, he⟩ := hf a b
  obtain ⟨hj, he'⟩ := hg a b
  obtain ⟨hk, he''⟩ := hh a b
  simp only [Matrix.sub_apply, Matrix.add_apply]
  exact ⟨(hi.add hj).sub hk, by rw [integral_sub (hi.fun_add hj) hk, integral_add hi hj,
    he, he', he'']⟩

variable [Fintype ι] [IsProbabilityMeasure μ]

theorem HasMean.prepend {d : ℕ} {T : (Fin d → α) → Matrix ι ι ℂ}
    (hf : HasMean μ F A) (ht : HasMean (iid μ d) T B) :
    HasMean (iid μ (d+1)) (fun x => F (x 0) * T (fun j => x j.succ)) (A*B) := by
  have hs : HasLaw (fun x : Fin (d+1) → α => (x 0, fun j : Fin d => x j.succ))
      (μ.prod (iid μ d)) (iid μ (d+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => μ) 0).hasLaw
  suffices HasMean (μ.prod (iid μ d)) (fun x => F x.1 * T x.2) (A*B) from this.comp hs
  intro a b
  have hi (c : ι) := (hf a c).1.mul_prod (ht c b).1
  simp only [Matrix.mul_apply]
  refine ⟨integrable_finsetSum _ (fun c _ => hi c), ?_⟩
  rw [integral_finsetSum _ (fun c _ => hi c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_prod_mul (fun x => F x a c) (fun y => T y c b), (hf a c).2, (ht c b).2]

theorem HasMean.pow [DecidableEq ι] (hf : HasMean μ F A) (n : ℕ) :
    HasMean (iid μ n) (fun x => (List.ofFn fun i => F (x i)).prod) (A^n) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, pow_zero]
    exact HasMean.one
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons, pow_succ']
    exact hf.prepend ih

end Integration

def mixed {R : Type*} [Ring R] (X Y : R) : ℕ → R
  | 0 => 1
  | r+1 => X * Y^r + Y * mixed X Y r - Y * Y^r

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (D : Fin 2 → Matrix ι ι ℂ) (V : Fin 2 → Fin 3 → Matrix ι ι ℂ) (f : Fin 2 → Bool)

def blockStep (m : ℕ) (x : Block d) :=
  tensor fun i => factor (D i) (V i) (f i) m x

private def keepStep (m : ℕ) (x : Block d) :=
  tensor fun i => if f i then factor (D i) (V i) (f i) m x else 1

private theorem fine_step (m : ℕ) (x : Sample) :
    jointStep (fineOnly f D) (fineOnly f V) m x =
      tensor (fun i => if f i then step (D i) (V i) m x else 1) := by
  refine congrArg tensor (funext fun i => ?_)
  cases h : f i
  · ext a b
    simp [step, affine, fineOnly, h]
  · simp [fineOnly, h]

private theorem keep_prod (m : ℕ) (x : Block d) :
    keepStep D V f m x =
      (List.ofFn fun j => jointStep (fineOnly f D) (fineOnly f V) m (x j)).prod := by
  induction d with
  | zero => simp [keepStep, factor]
  | succ d ih =>
    rw [List.ofFn_succ, List.prod_cons, ← ih (fun i => x i.succ), fine_step,
      keepStep, keepStep, ← tensor_mul]
    refine congrArg tensor (funext fun i => ?_)
    cases f i <;> simp [factor, List.ofFn_succ]

private theorem combine_tensor (hf : f 0 = true ∨ f 1 = true) (X Y : Fin 2 → Matrix ι ι ℂ) :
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

private theorem block_succ (hf : f 0 = true ∨ f 1 = true) (m : ℕ) (x : Block (d+1)) :
    blockStep D V f m x =
      jointStep D V m (x 0) * keepStep D V f m (fun j => x j.succ) +
      jointStep (fineOnly f D) (fineOnly f V) m (x 0) * blockStep D V f m (fun j => x j.succ) -
      jointStep (fineOnly f D) (fineOnly f V) m (x 0) * keepStep D V f m (fun j => x j.succ) := by
  rw [fine_step, jointStep, keepStep, blockStep, blockStep, ← combine_tensor f hf]
  refine congrArg tensor (funext fun i => ?_)
  cases f i
  · simp only [factor, Bool.false_eq_true, ite_false, Fin.sum_univ_succ]
    abel
  · simp [factor, List.ofFn_succ]

private theorem joint_mean (m : ℕ) :
    HasMean (noiseLaw m) (jointStep D V m) (meanStep D V m) :=
  fun a b => ⟨integrable_jointStep D V m a b, rfl⟩

def blockMean (d m : ℕ) :=
  mixed (meanStep D V m) (meanStep (fineOnly f D) (fineOnly f V) m) d

theorem block_mean (hf : f 0 = true ∨ f 1 = true) (d m : ℕ) :
    HasMean (iid (noiseLaw m) d) (blockStep D V f m) (blockMean D V f d m) := by
  induction d with
  | zero =>
    have he : blockStep D V f m (d := 0) = fun _ => 1 := by
      funext x
      simp [blockStep, factor]
    rw [he, blockMean, mixed]
    exact HasMean.one
  | succ d ih =>
    have hy := joint_mean (fineOnly f D) (fineOnly f V) m
    have hk : HasMean (iid (noiseLaw m) d) (keepStep D V f m)
        (meanStep (fineOnly f D) (fineOnly f V) m ^ d) := by
      rw [funext (keep_prod D V f m)]
      exact hy.pow d
    rw [funext (block_succ D V f hf m), blockMean, mixed]
    exact ((joint_mean D V m).prepend hk).add_sub (hy.prepend ih) (hy.prepend hk)

theorem mixed_expectation (hf : f 0 = true ∨ f 1 = true) (hd : 1 ≤ d)
    (N : ℕ) (a b : Fin 2 → ι) :
    Integrable (fun ω => ∏ i, E (D i) (V i) (if f i then d*N else N) ω (a i) (b i)) prob ∧
    (∫ ω, ∏ i, E (D i) (V i) (if f i then d*N else N) ω (a i) (b i) ∂prob) =
      (blockMean D V f d (d*N) ^ N) a b := by
  have he (ω : Ω) :
      (∏ i, E (D i) (V i) (if f i then d*N else N) ω (a i) (b i)) =
        (List.ofFn fun j => blockStep D V f (d*N) (blocks d N ω j)).prod a b := by
    have h := tensor_list_prod (List.ofFn fun j : Fin N =>
      fun i => factor (D i) (V i) (f i) (d*N) (blocks d N ω j))
    simp only [List.map_ofFn, Function.comp_def, prod_factor _ _ hd] at h
    exact congrArg (fun M => M a b) h
  simp_rw [he]
  exact (((block_mean D V f hf d (d*N)).pow N).comp (blocks_law d N)) a b

end Hubbard.TraceReplica.Refine
