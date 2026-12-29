module

public import Hubbard.TraceExpansionEuler
public import Hubbard.TraceUniformMoment

/-!
# Small-time expansions of the Brownian solution

The two lifted products give exact second- and third-order remainder
identities. On the dyadic meshes their first-order sum is the common
Brownian endpoint. At parameter zero the lifted drift squares to zero,
so the expectation of the quadratic coefficient is the original drift.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceReplica
open TraceBrownian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)

namespace Expansion

omit [Fintype ι] [DecidableEq ι] in
theorem endpoint :
    ∀ᵐ ω ∂prob, ∀ N : ℕ, 0 < N →
      ∑ t, linear V (inc N t ω) = ∑ i, W i 1 ω • V i := by
  filter_upwards [ae_all_iff.mpr B_zero_ae,ae_all_iff.mpr (fun i => W_ae_eq_B i 1)]
    with ω h₀ h₁
  intro N hN
  rw [show (∑ t, linear V (inc N t ω)) = ∑ t, ∑ i, inc N t ω i • V i from rfl,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul,TraceSystem.Split.sum_inc N hN,h₀ i,sub_zero,h₁ i]

/-- Continuous projection onto a specified block of the lifted solution. -/
def project {n : ℕ} (s t : Fin n) :
    Matrix (Fin n × ι) (Fin n × ι) ℂ →L[ℝ] Matrix ι ι ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => Matrix.of fun i j => M (s,i) (t,j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem remD_zero_sq : remD D 0 ^ 2 = 0 := by
  rw [remD,← map_pow,← map_zero (pack (ι := ι) 3)]
  apply congrArg (pack 3)
  rw [sq]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_three]

theorem exp_remD_zero : NormedSpace.exp (remD D 0) = 1 + remD D 0 := by
  have h := (hasSum_nat_add_iff' 2).mpr
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (remD D 0))
  have hz := h.unique (hasSum_zero.congr_fun fun i => by
    rw [pow_add,remD_zero_sq,mul_zero,smul_zero])
  rw [sub_eq_zero] at hz
  simpa [sum_range_succ] using hz

end Expansion

/-- With both coefficients zero every Euler product is the identity. -/
theorem solution_zero (ω : Ω) :
    solution (0 : Matrix ι ι ℂ) (fun _ => 0) ω = 1 := by
  have he (N : ℕ) : E (0 : Matrix ι ι ℂ) (fun _ => 0) N ω = 1 := by
    simp [E,P,Expansion.step_eq,List.ofFn_const,List.prod_replicate]
  apply Matrix.ext
  intro i j
  rw [solution,Matrix.of_apply]
  apply Tendsto.limUnder_eq
  simp only [he]
  exact tendsto_const_nhds

theorem ae_solution_zero :
    ∀ᵐ ω ∂prob, solution (0 : Matrix ι ι ℂ) (fun _ => 0) ω = 1 :=
  ae_of_all _ solution_zero

variable [Nonempty ι]

/-- No division by `a` occurs, including at `a = 0`. -/
theorem ae_solution_expansion (a : ℝ) :
    ∀ᵐ ω ∂prob, solution ((a^2 : ℝ) • D) (fun i => a • V i) ω =
      1 + a • (∑ i, W i 1 ω • V i) + a^2 • remainder D V a ω := by
  filter_upwards [ae_tendsto_solution (a^2 • D) (fun i => a • V i),
    ae_tendsto_solution (remD D a) (remV V a),Expansion.endpoint V] with ω hs hr hw
  apply Matrix.ext
  intro i j
  have ht := ((hr (0,i) (2,j)).const_smul (a^2)).const_add
    ((1 + a • (∑ l, W l 1 ω • V l)) i j)
  refine tendsto_nhds_unique (hs i j) (ht.congr fun n => ?_)
  rw [Expansion.euler_expansion,hw (2^n) (by positivity)]
  rfl

/-- The quadratic remainder itself has an exact first-order expansion
whose remainder is the `(0,3)` block of the four-level solution. -/
theorem ae_remainder_expansion (a : ℝ) :
    ∀ᵐ ω ∂prob, remainder D V a ω = remainder D V 0 ω + a • remainder3 D V a ω := by
  filter_upwards [ae_tendsto_solution (remD D a) (remV V a),
    ae_tendsto_solution (remD D 0) (remV V 0),ae_tendsto_solution (rem3D D a) (rem3V V a)]
    with ω ha h₀ h₃
  apply Matrix.ext
  intro i j
  have ht := (h₀ (0,i) (2,j)).add ((h₃ (0,i) (3,j)).const_smul a)
  refine tendsto_nhds_unique (ha (0,i) (2,j)) (ht.congr fun n => ?_)
  exact congrArg (fun M : Matrix ι ι ℂ => M i j) (Expansion.euler_remainder D V a (2^n) ω).symm

theorem ae_solution_expansion3 (a : ℝ) :
    ∀ᵐ ω ∂prob, solution ((a^2 : ℝ) • D) (fun i => a • V i) ω =
      1 + a • (∑ i, W i 1 ω • V i) + a^2 • remainder D V 0 ω +
        a^3 • remainder3 D V a ω := by
  filter_upwards [ae_solution_expansion D V a,ae_remainder_expansion D V a] with ω h h'
  rw [h,h',smul_add,smul_smul,← pow_succ,← add_assoc]

theorem integrable_remainder (a : ℝ) : Integrable (remainder D V a) prob :=
  (Expansion.project (ι := ι) (0 : Fin 3) 2).integrable_comp
    (integrable_solution (remD D a) (remV V a))

/-- Bochner expectation of the matrix coefficient at second order. -/
theorem integral_remainder_zero : (∫ ω, remainder D V 0 ω ∂prob) = D := by
  let L := Expansion.project (ι := ι) (0 : Fin 3) 2
  change (∫ ω, L (solution (remD D 0) (remV V 0) ω) ∂prob) = D
  rw [L.integral_comp_comm (integrable_solution _ _),integral_solution,Expansion.exp_remD_zero]
  apply Matrix.ext
  intro i j
  change (1 + remD D 0) (0,i) (2,j) = D i j
  rw [Matrix.add_apply,Matrix.one_apply_ne (by simp),zero_add]
  rfl

end Hubbard.TraceReplica
