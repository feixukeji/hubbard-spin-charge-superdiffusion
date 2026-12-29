module

public import Hubbard.TraceBrownian
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Independent vector increments and ordered matrix products

Regroup the scalar Brownian increments by time. Their product law factors
each scalar word in the finite path expansion of a matrix entry. The order
of the matrices is unchanged, including for time-dependent factors.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace Hubbard.TraceBrownian

def inc (N : ℕ) (i : Fin N) (ω : Ω) (a : Fin 3) : ℝ := Δ N a i ω

def noiseLaw (N : ℕ) : Measure (Fin 3 → ℝ) :=
  Measure.pi (fun _ : Fin 3 => gaussianReal 0 (1 / (N : ℝ≥0)))

instance noiseLaw_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (noiseLaw N) := by
  unfold noiseLaw
  infer_instance

@[fun_prop] theorem measurable_inc (N : ℕ) (i : Fin N) : Measurable (inc N i) :=
  measurable_pi_iff.mpr fun a => measurable_Δ N a i

/-- Regroup the `3N` independent scalar increments into `N` triples. -/
theorem inc_joint_law (N : ℕ) :
    HasLaw (fun ω i => inc N i ω) (Measure.pi (fun _ : Fin N => noiseLaw N)) prob := by
  let μ := gaussianReal 0 (1 / (N : ℝ≥0))
  have hs : iIndepFun (fun ia : Fin N × Fin 3 => Δ N ia.2 ia.1) prob :=
    (iIndepFun_Δ N).precomp (Equiv.prodComm (Fin N) (Fin 3)).injective
  have hflat : HasLaw (fun ω (ia : Fin N × Fin 3) => Δ N ia.2 ia.1 ω)
      (Measure.pi (fun _ : Fin N × Fin 3 => μ)) prob :=
    hs.hasLaw_pi (fun ia => Δ_hasLaw N ia.2 ia.1)
  have hc : HasLaw (MeasurableEquiv.curry (Fin N) (Fin 3) ℝ)
      (Measure.pi (fun _ : Fin N => noiseLaw N)) (Measure.pi (fun _ : Fin N × Fin 3 => μ)) := by
    refine ⟨by fun_prop, ?_⟩
    simpa only [Measure.infinitePi_eq_pi, noiseLaw] using
      Measure.infinitePi_map_curry (fun (_ : Fin N) (_ : Fin 3) => μ)
  exact hc.comp hflat

theorem inc_hasLaw (N : ℕ) (i : Fin N) : HasLaw (inc N i) (noiseLaw N) prob :=
  (measurePreserving_eval (fun _ : Fin N => noiseLaw N) i).hasLaw.comp (inc_joint_law N)

theorem iIndepFun_inc (N : ℕ) : iIndepFun (inc N) prob :=
  (iIndepFun_iff_hasLaw_pi_pi (inc_hasLaw N)).mpr (inc_joint_law N)

section Words

variable {N : ℕ} (f : Fin N → (Fin 3 → ℝ) → ℂ)
  (hf : ∀ i, Integrable (f i) (noiseLaw N))
include hf

theorem integrable_inc_prod : Integrable (fun ω => ∏ i, f i (inc N i ω)) prob :=
  (inc_joint_law N).integrable_comp
    (Integrable.fintype_prod (μ := fun _ => noiseLaw N) hf)

theorem integral_inc_prod :
    (∫ ω, ∏ i, f i (inc N i ω) ∂prob) = ∏ i, ∫ x, f i x ∂noiseLaw N := by
  have hi := Integrable.fintype_prod (μ := fun _ => noiseLaw N) hf
  exact ((inc_joint_law N).integral_comp hi.aestronglyMeasurable).trans
    (integral_fintype_prod_eq_prod (μ := fun _ => noiseLaw N) f)

end Words

variable {ι : Type*}

def pathVertices {N : ℕ} (a : ι) (p : Fin N → ι) : Fin (N+1) → ι := Fin.cons a p

variable [Fintype ι] [DecidableEq ι]

/-- Sum over paths starting at `a`; the final identity entry selects paths
ending at `b` and also handles the empty product. -/
theorem matrix_prod_paths {N : ℕ} (A : Fin N → Matrix ι ι ℂ) (a b : ι) :
    (List.ofFn A).prod a b =
      ∑ p : Fin N → ι, (∏ i, A i (pathVertices a p i.castSucc) (p i)) *
        (1 : Matrix ι ι ℂ) (pathVertices a p (Fin.last N)) b := by
  induction N generalizing a with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil, Fintype.sum_unique, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul, Matrix.one_apply, pathVertices, Fin.last_zero, Fin.cons_zero]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Matrix.one_apply, pathVertices, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.castSucc_zero, Fin.castSucc_succ, ← Fin.succ_last, Fin.cons_zero, Fin.cons_succ, mul_assoc]
    rfl

/-- Entrywise integrability and expectation for a different matrix at each step.
Integrability of the scalar entries already includes the a.e. measurability needed here. -/
theorem matrix_prod_expectation {N : ℕ} (U : Fin N → (Fin 3 → ℝ) → Matrix ι ι ℂ)
    (hU : ∀ i a b, Integrable (fun x => U i x a b) (noiseLaw N)) (a b : ι) :
    Integrable (fun ω => (List.ofFn fun i => U i (inc N i ω)).prod a b) prob ∧
    (∫ ω, (List.ofFn fun i => U i (inc N i ω)).prod a b ∂prob) =
      (List.ofFn fun i => Matrix.of fun j k => ∫ x, U i x j k ∂noiseLaw N).prod a b := by
  let f := fun (p : Fin N → ι) (i : Fin N) (x : Fin 3 → ℝ) =>
    U i x (pathVertices a p i.castSucc) (p i)
  let c := fun p : Fin N → ι => (1 : Matrix ι ι ℂ) (pathVertices a p (Fin.last N)) b
  have hf (p : Fin N → ι) (i : Fin N) : Integrable (f p i) (noiseLaw N) := hU i _ _
  have hi (p : Fin N → ι) :
      Integrable (fun ω => (∏ i, f p i (inc N i ω)) * c p) prob :=
    (integrable_inc_prod (f p) (hf p)).mul_const _
  simp_rw [matrix_prod_paths, Matrix.of_apply]
  refine ⟨integrable_finsetSum _ (fun p _ => hi p), ?_⟩
  rw [integral_finsetSum _ (fun p _ => hi p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_mul_const, integral_inc_prod (f p) (hf p)]

/-- Ordered product of the same one-step matrix function at every mesh interval. -/
def P (N : ℕ) (U : (Fin 3 → ℝ) → Matrix ι ι ℂ) (ω : Ω) : Matrix ι ι ℂ :=
  (List.ofFn fun i : Fin N => U (inc N i ω)).prod

@[fun_prop] theorem measurable_P (N : ℕ) (U : (Fin 3 → ℝ) → Matrix ι ι ℂ)
    (hU : Measurable U) : Measurable (P N U) := by
  apply Measurable.of_eval_matrix
  intro a b
  simp_rw [P, matrix_prod_paths]
  refine Finset.measurable_fun_sum _ fun p _ => Measurable.mul ?_ measurable_const
  exact Finset.measurable_fun_prod _ fun i _ => (hU.comp (measurable_inc N i)).eval_matrix

theorem integrable_P (N : ℕ) (U : (Fin 3 → ℝ) → Matrix ι ι ℂ)
    (hU : ∀ a b, Integrable (fun x => U x a b) (noiseLaw N)) (a b : ι) :
    Integrable (fun ω => P N U ω a b) prob :=
  (matrix_prod_expectation (fun _ : Fin N => U) (fun _ => hU) a b).1

theorem integral_P (N : ℕ) (U : (Fin 3 → ℝ) → Matrix ι ι ℂ)
    (hU : ∀ a b, Integrable (fun x => U x a b) (noiseLaw N)) (a b : ι) :
    (∫ ω, P N U ω a b ∂prob) =
      ((Matrix.of fun i j => ∫ x, U x i j ∂noiseLaw N) ^ N) a b := by
  simpa only [P, List.ofFn_const, List.prod_replicate] using
    (matrix_prod_expectation (fun _ : Fin N => U) (fun _ => hU) a b).2

end Hubbard.TraceBrownian
