module

public import Hubbard.TraceSplitLawGrid

/-! # Joint splitting of an ordered Euler product and the driving endpoint -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem.Split
open TraceBrownian TraceReplica

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multiply in time order and normalize the sum of the two endpoints. -/
def join (p : (Matrix ι ι ℂ × ℝ) × (Matrix ι ι ℂ × ℝ)) :=
  (p.1.1 * p.2.1, (p.1.2 + p.2.2) / Real.sqrt 2)

@[fun_prop] theorem measurable_join : Measurable (join (ι := ι)) := by
  unfold join
  fun_prop

omit [DecidableEq ι] in
theorem continuous_join : Continuous (join (ι := ι)) := by
  unfold join
  fun_prop

variable (A : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)

def halfDrift := (2 : ℂ)⁻¹ • A
def halfNoise (a : Fin 3) := (Real.sqrt 2 : ℂ)⁻¹ • V a

omit [Fintype ι] in
theorem step_half (N : ℕ) (x : Fin 3 → ℝ) :
    step A V (N+N) (fun a => x a / Real.sqrt 2) =
      step (halfDrift A) (halfNoise V) N x := by
  ext i j
  simp only [step, Matrix.of_apply, affine, halfDrift, halfNoise, Matrix.smul_apply,
    smul_eq_mul, Nat.cast_add, ← two_mul (N : ℂ), mul_inv_rev, div_eq_mul_inv,
    Complex.ofReal_mul, Complex.ofReal_inv, mul_assoc]

def jointEuler (a : Fin 3) (N : ℕ) (ω : Ω) :=
  (E A V N ω, ∑ i, inc N i ω a)

private def block (N : ℕ) (x : Grid N) :=
  (List.ofFn fun i => step A V (N+N) (x i)).prod

@[fun_prop] private theorem measurable_block (N : ℕ) : Measurable (block A V N) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp_rw [block, matrix_prod_paths]
  refine Finset.measurable_fun_sum _ fun p _ => Measurable.mul ?_ measurable_const
  exact Finset.measurable_fun_prod _ fun t _ =>
    (measurable_affine _ _ _ _).comp (measurable_pi_apply t)

private def readBlocks (a : Fin 3) (N : ℕ) (x : Grid N × Grid N) :=
  (block A V N x.1 * block A V N x.2, (∑ i, x.1 i a) + ∑ i, x.2 i a)

private theorem read_full (a : Fin 3) (N : ℕ) (ω : Ω) :
    readBlocks A V a N (halves N (fun i => inc (N+N) i ω)) = jointEuler A V a (N+N) ω := by
  rw [jointEuler, E, P, List.ofFn_add, List.prod_append, Fin.sum_univ_add]
  rfl

private theorem read_halves (a : Fin 3) (N : ℕ) (ω : Ω × Ω) :
    readBlocks A V a N (scaled N ω.1, scaled N ω.2) =
      join (jointEuler (halfDrift A) (halfNoise V) a N ω.1,
            jointEuler (halfDrift A) (halfNoise V) a N ω.2) := by
  have h (w : Ω) : block A V N (scaled N w) = E (halfDrift A) (halfNoise V) N w := by
    have hs (i : Fin N) : step A V (N+N) (scaled N w i) =
        step (halfDrift A) (halfNoise V) N (inc N i w) := step_half A V N _
    simp only [block, hs, E, P]
  rw [readBlocks, h, h]
  simp only [join, jointEuler, scaled, add_div, Finset.sum_div]

/-- Joint finite-grid identity for arbitrary drift and noise matrices.
The scalar coordinate uses exactly the increments in the product. -/
theorem euler_law (a : Fin 3) (N : ℕ) :
    IdentDistrib (jointEuler A V a (N+N))
      (fun ω : Ω × Ω =>
        join (jointEuler (halfDrift A) (halfNoise V) a N ω.1,
              jointEuler (halfDrift A) (halfNoise V) a N ω.2)) prob (prob.prod prob) := by
  have hm : Measurable (readBlocks A V a N) := by
    unfold readBlocks
    fun_prop
  have h := (grid_law N).comp hm
  simp only [Function.comp_def, read_full, read_halves] at h
  exact h

end Hubbard.TraceSystem.Split
