module

public import Hubbard.TraceStepExpansion

/-!
# One Gaussian Euler step for a product of scalar components

All factors see the same three-dimensional increment. At order `1/N`
one can either use one drift term or contract two linear noise terms.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
namespace Hubbard.TraceBrownian

variable {k : ℕ} (a d : Fin k → ℂ) (v : Fin k → Fin 3 → ℂ)

def F (N : ℕ) (x : Fin 3 → ℝ) : ℂ := ∏ i, affine (a i) (d i) (v i) N x

@[fun_prop] theorem measurable_F (N : ℕ) : Measurable (F a d v N) :=
  Finset.measurable_fun_prod _ fun i _ => measurable_affine (a i) (d i) (v i) N

theorem integrable_F (N : ℕ) : Integrable (F a d v N) (noiseLaw N) :=
  integrable_affine_prod a d v N

namespace Step

/-- The subset indexes exactly those factors for which the linear noise was selected. -/
theorem integral_F_sum (N : ℕ) :
    (∫ x, F a d v N x ∂noiseLaw N) =
      ∑ s ∈ (univ : Finset (Fin k)).powerset,
        (∫ x, ∏ i ∈ s, linear (v i) x ∂noiseLaw N) *
          ∏ i ∈ univ \ s, (a i + (N:ℂ)⁻¹ * d i) := by
  have he (x : Fin 3 → ℝ) : F a d v N x =
      ∑ s ∈ (univ : Finset (Fin k)).powerset, (∏ i ∈ s, linear (v i) x) *
        ∏ i ∈ univ \ s, (a i + (N:ℂ)⁻¹ * d i) := by
    rw [← Finset.prod_add (fun i => linear (v i) x) (fun i => a i + (N:ℂ)⁻¹ * d i)]
    exact prod_congr rfl fun _ _ => add_comm _ _
  simp_rw [he]
  rw [integral_finsetSum _ (fun s _ => (integrable_linear_prod N v s).mul_const _)]
  exact sum_congr rfl fun _ _ => integral_mul_const _ _

private theorem pair_coefficient :
    (∑ s ∈ (univ : Finset (Fin k)).powerset,
      if s.card = 2 then moment v s * (∏ i ∈ univ \ s, a i) else 0) =
      ∑ i, ∑ j with i < j, (∑ l, v i l * v j l) * ∏ u ∈ (univ.erase i).erase j, a u := by
  rw [sum_pairs univ (fun s => moment v s * ∏ i ∈ univ \ s, a i)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
  have hij := (mem_filter.mp hj).2
  have hd : univ \ ({i,j} : Finset (Fin k)) = (univ.erase i).erase j := by
    ext u
    simp
    tauto
  rw [moment_pair v (ne_of_lt hij), hd]

theorem first_affine_prod :
    First (fun N => ∫ x, F a d v N x ∂noiseLaw N) (∏ i, a i)
      ((∑ i, d i * ∏ j ∈ univ.erase i, a j) +
        ∑ i, ∑ j with i < j, (∑ l, v i l * v j l) * ∏ u ∈ (univ.erase i).erase j, a u) := by
  have h := First.sum (univ : Finset (Fin k)).powerset fun s =>
    (first_moment v s).mul (first_drift a d (univ \ s))
  have he : (∅ : Finset (Fin k)) ∈ (univ : Finset (Fin k)).powerset := by simp
  simp only [ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq', ite_eq_left he,
    sdiff_empty, pair_coefficient] at h
  simp_rw [integral_F_sum]
  rw [add_comm (∑ i, d i * ∏ j ∈ univ.erase i, a j)]
  exact h

end Step

/-- A uniform second-order remainder for every fixed finite list of complex components. -/
theorem integral_F_error :
    ∃ C > (0:ℝ), ∀ N : ℕ, 1 ≤ N →
      ‖(∫ x, F a d v N x ∂noiseLaw N) -
        ((∏ i, a i) + (N:ℂ)⁻¹ * ((∑ i, d i * ∏ j ∈ univ.erase i, a j) +
          (∑ i, ∑ j with i < j, (∑ l, v i l * v j l) *
            ∏ u ∈ (univ.erase i).erase j, a u)))‖ ≤ C / (N:ℝ)^2 :=
  (Step.first_affine_prod a d v).bound

end Hubbard.TraceBrownian
