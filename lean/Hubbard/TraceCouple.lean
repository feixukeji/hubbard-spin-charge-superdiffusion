module

public import Hubbard.TraceReplica
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Data.List.OfFn

/-!
# Coupling two consecutive Brownian meshes

The two fine increments in each coarse interval form one independent
sample with product law. The equality of increments is pathwise, so the
coarse and fine Euler products can be read from these same samples. The
expectation formula uses only entrywise integrability of a one-pair matrix.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Hubbard.TraceCouple
open TraceBrownian TraceReplica

abbrev NoisePair := (Fin 3 → ℝ) × (Fin 3 → ℝ)

def paired (N : ℕ) (i : Fin N) (ω : Ω) : NoisePair :=
  (inc (2*N) ⟨2*i.val, by omega⟩ ω, inc (2*N) ⟨2*i.val+1, by omega⟩ ω)

def law (N : ℕ) : Measure NoisePair := (noiseLaw (2*N)).prod (noiseLaw (2*N))

instance law_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (law N) := by
  unfold law
  infer_instance

@[fun_prop] theorem measurable_paired (N : ℕ) (i : Fin N) : Measurable (paired N i) := by
  unfold paired
  fun_prop

theorem paired_hasLaw (N : ℕ) (i : Fin N) : HasLaw (paired N i) (law N) prob := by
  let j : Fin (2*N) := ⟨2*i.val, by omega⟩
  let k : Fin (2*N) := ⟨2*i.val+1, by omega⟩
  have h : j ≠ k := by simp [j, k]
  exact ((iIndepFun_inc (2*N)).indepFun h).hasLaw_prod (inc_hasLaw _ j) (inc_hasLaw _ k)

theorem paired_identDistrib (N : ℕ) (i j : Fin N) :
    IdentDistrib (paired N i) (paired N j) prob prob :=
  (paired_hasLaw N i).identDistrib (paired_hasLaw N j)

/-- Reindex all fine increments by a coarse interval and a half-interval.
Currying their joint law groups the halves without losing joint independence. -/
theorem iIndepFun_paired (N : ℕ) : iIndepFun (paired N) prob := by
  let idx := fun ij : Fin N × Fin 2 => (⟨2*ij.1.val + ij.2.val, by omega⟩ : Fin (2*N))
  have hinj : Function.Injective idx := by
    intro x y h
    have he := congrArg Fin.val h
    dsimp only [idx] at he
    apply Prod.ext <;> apply Fin.ext <;> omega
  let Y := fun (i : Fin N) (ω : Ω) (j : Fin 2) => inc (2*N) (idx (i,j)) ω
  let ν := Measure.pi (fun _ : Fin 2 => noiseLaw (2*N))
  have hflat : HasLaw (fun ω (ij : Fin N × Fin 2) => inc (2*N) (idx ij) ω)
      (Measure.pi (fun _ : Fin N × Fin 2 => noiseLaw (2*N))) prob :=
    ((iIndepFun_inc (2*N)).precomp hinj).hasLaw_pi (fun ij => inc_hasLaw _ (idx ij))
  have hc : HasLaw (MeasurableEquiv.curry (Fin N) (Fin 2) (Fin 3 → ℝ))
      (Measure.pi (fun _ : Fin N => ν))
      (Measure.pi (fun _ : Fin N × Fin 2 => noiseLaw (2*N))) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [Measure.infinitePi_eq_pi, ν] using
      Measure.infinitePi_map_curry (fun (_ : Fin N) (_ : Fin 2) => noiseLaw (2*N))
  have hY : HasLaw (fun ω i => Y i ω) (Measure.pi (fun _ : Fin N => ν)) prob := hc.comp hflat
  have hν (i : Fin N) : HasLaw (Y i) ν prob :=
    (measurePreserving_eval (fun _ : Fin N => ν) i).hasLaw.comp hY
  have hind := (iIndepFun_iff_hasLaw_pi_pi hν).mpr hY
  exact hind.comp (fun _ y => (y 0, y 1)) (fun _ => by fun_prop)

theorem paired_joint_law (N : ℕ) :
    HasLaw (fun ω i => paired N i ω) (Measure.pi (fun _ : Fin N => law N)) prob :=
  (iIndepFun_paired N).hasLaw_pi (paired_hasLaw N)

/-- Cancellation of the common midpoint, for every sample path. -/
theorem inc_eq_paired (N : ℕ) (i : Fin N) (ω : Ω) :
    inc N i ω = (paired N i ω).1 + (paired N i ω).2 := by
  have hl : ((2*i.val : ℕ) : ℝ≥0) / ((2*N : ℕ) : ℝ≥0) = (i.val : ℝ≥0) / N := by
    push_cast
    exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ≥0) ≠ 0)
  have hr : (((2*i.val+1 : ℕ) : ℝ≥0) + 1) / ((2*N : ℕ) : ℝ≥0) =
      ((i.val : ℝ≥0)+1) / N := by
    push_cast
    rw [show 2*(i.val : ℝ≥0)+1+1 = 2*((i.val : ℝ≥0)+1) by ring]
    exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ≥0) ≠ 0)
  funext a
  simp only [paired, inc, Δ, Pi.add_apply, Pi.sub_apply, hl, hr]
  rw [Nat.cast_succ]
  abel

private theorem prod_adjacent {R : Type*} [Monoid R] {N : ℕ} (f : Fin (2*N) → R) :
    (List.ofFn fun i : Fin N =>
      f ⟨2*i.val, by omega⟩ * f ⟨2*i.val+1, by omega⟩).prod = (List.ofFn f).prod := by
  rw [List.ofFn_mul' f, List.prod_flatten, List.map_ofFn]
  simp only [Function.comp_def, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one]
  rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A coarse step or the ordered product of its two fine steps. -/
def factor (f : Bool) (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ) (N : ℕ)
    (xy : NoisePair) : Matrix ι ι ℂ :=
  if f then step D V (2*N) xy.1 * step D V (2*N) xy.2
  else step D V N (xy.1 + xy.2)

theorem prod_factor (f : Bool) (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)
    (N : ℕ) (ω : Ω) :
    (List.ofFn fun i => factor f D V N (paired N i ω)).prod =
      E D V (if f then 2*N else N) ω := by
  cases f
  · simp only [factor, Bool.false_eq_true, ite_false, ← inc_eq_paired]
    rfl
  · exact prod_adjacent (fun i : Fin (2*N) => step D V (2*N) (inc (2*N) i ω))

section Scalar

variable {N : ℕ} (f : Fin N → NoisePair → ℂ) (hf : ∀ i, Integrable (f i) (law N))
include hf

theorem integrable_word : Integrable (fun ω => ∏ i, f i (paired N i ω)) prob :=
  (paired_joint_law N).integrable_comp (Integrable.fintype_prod (μ := fun _ => law N) hf)

theorem integral_word :
    (∫ ω, ∏ i, f i (paired N i ω) ∂prob) = ∏ i, ∫ xy, f i xy ∂law N := by
  have hi := Integrable.fintype_prod (μ := fun _ => law N) hf
  exact ((paired_joint_law N).integral_comp hi.aestronglyMeasurable).trans
    (integral_fintype_prod_eq_prod (μ := fun _ => law N) f)

end Scalar

/-- Entrywise one-step mean with respect to the product of two vector laws. -/
def mean (N : ℕ) (U : NoisePair → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => ∫ xy, U xy a b ∂law N

variable (N : ℕ) (U : NoisePair → Matrix ι ι ℂ)
  (hU : ∀ a b, Integrable (fun xy => U xy a b) (law N))
include hU

/-- Expand an entry as a sum over paths in the matrix index set. Each
path uses exactly one integrable function of each independent pair. -/
theorem matrix_prod_expectation (a b : ι) :
    Integrable (fun ω => (List.ofFn fun i => U (paired N i ω)).prod a b) prob ∧
    (∫ ω, (List.ofFn fun i => U (paired N i ω)).prod a b ∂prob) = (mean N U ^ N) a b := by
  let f := fun (p : Fin N → ι) (i : Fin N) (xy : NoisePair) =>
    U xy (pathVertices a p i.castSucc) (p i)
  let c := fun p : Fin N → ι => (1 : Matrix ι ι ℂ) (pathVertices a p (Fin.last N)) b
  have hf (p : Fin N → ι) (i : Fin N) : Integrable (f p i) (law N) := hU _ _
  have hi (p : Fin N → ι) :
      Integrable (fun ω => (∏ i, f p i (paired N i ω)) * c p) prob :=
    (integrable_word (f p) (hf p)).mul_const _
  have hp : mean N U ^ N = (List.ofFn fun _ : Fin N => mean N U).prod := by
    rw [List.ofFn_const, List.prod_replicate]
  rw [hp]
  simp_rw [matrix_prod_paths, mean, Matrix.of_apply]
  refine ⟨integrable_finsetSum _ (fun p _ => hi p), ?_⟩
  rw [integral_finsetSum _ (fun p _ => hi p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_mul_const, integral_word (f p) (hf p)]

theorem integrable_prod (a b : ι) :
    Integrable (fun ω => (List.ofFn fun i => U (paired N i ω)).prod a b) prob :=
  (matrix_prod_expectation N U hU a b).1

theorem integral_prod (a b : ι) :
    (∫ ω, (List.ofFn fun i => U (paired N i ω)).prod a b ∂prob) =
      ((Matrix.of fun i j => ∫ xy, U xy i j ∂law N) ^ N) a b :=
  (matrix_prod_expectation N U hU a b).2

end Hubbard.TraceCouple
