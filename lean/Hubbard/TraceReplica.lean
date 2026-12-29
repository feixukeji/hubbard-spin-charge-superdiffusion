module

public import Hubbard.TraceReplicaStep
public import Hubbard.TracePower

/-!
# Replica moments of the Brownian Euler product

Every slot sees the same three increments during a single time step.
Different steps are independent. Their ordered tensor product has mean
`meanStep D V N ^ N`, which converges in operator norm to the exponential
of the drift and pair contractions. The rate is uniform in the two
multi-indices.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceReplica
open TraceBrownian TraceTensor

variable {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : Fin k → Matrix ι ι ℂ) (V : Fin k → Fin 3 → Matrix ι ι ℂ)

theorem tensor_E (N : ℕ) (ω : Ω) :
    tensor (fun i => E (D i) (V i) N ω) = P N (jointStep D V N) ω := by
  have h := tensor_list_prod (List.ofFn fun t : Fin N =>
    fun i => step (D i) (V i) N (inc N t ω))
  simpa only [List.map_ofFn,Function.comp_def,E,P,jointStep] using h

theorem prod_E (N : ℕ) (ω : Ω) (a b : Fin k → ι) :
    (∏ i, E (D i) (V i) N ω (a i) (b i)) = P N (jointStep D V N) ω a b := by
  rw [← tensor_E,tensor_apply]

theorem integrable_prod_E (N : ℕ) (a b : Fin k → ι) :
    Integrable (fun ω => ∏ i, E (D i) (V i) N ω (a i) (b i)) prob := by
  simp_rw [prod_E]
  exact integrable_P N _ (integrable_jointStep D V N) a b

theorem integral_prod_E (N : ℕ) (a b : Fin k → ι) :
    (∫ ω, ∏ i, E (D i) (V i) N ω (a i) (b i) ∂prob) = (meanStep D V N ^ N) a b := by
  simp_rw [prod_E]
  exact integral_P N _ (integrable_jointStep D V N) a b

variable [Nonempty ι]

theorem meanStep_pow_error :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N →
      ‖meanStep D V N ^ N - exp (gen D V)‖ ≤ C / (N:ℝ) := by
  obtain ⟨M,hM,hm⟩ := meanStep_error D V
  obtain ⟨C,hC,hc⟩ := TracePower.pow_error_rate (gen D V) M hM
  exact ⟨C,hC,fun N hN => hc N hN _ (hm N hN)⟩

/-- One constant works for every pair of input and output multi-indices. -/
theorem integral_prod_E_error :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ a b : Fin k → ι,
      ‖(∫ ω, ∏ i, E (D i) (V i) N ω (a i) (b i) ∂prob) -
        exp (gen D V) a b‖ ≤ C / (N:ℝ) := by
  obtain ⟨C,hC,h⟩ := meanStep_pow_error D V
  refine ⟨C,hC,fun N hN a b => ?_⟩
  rw [integral_prod_E,← Matrix.sub_apply]
  exact (norm_entry_le _ _ _).trans (h N hN)

theorem tendsto_integral_prod_E (a b : Fin k → ι) :
    Tendsto (fun N : ℕ => ∫ ω, ∏ i, E (D i) (V i) N ω (a i) (b i) ∂prob)
      atTop (𝓝 (exp (gen D V) a b)) := by
  obtain ⟨C,_,h⟩ := integral_prod_E_error D V
  have ht : Tendsto (fun N : ℕ => C / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop (1:ℕ)).mono fun N hN => h N hN a b) ht

end Hubbard.TraceReplica
