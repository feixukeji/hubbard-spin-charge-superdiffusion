module

public import Hubbard.TraceTwoMeshMean
import Mathlib.Tactic.NoncommRing

/-!
# Second moments on consecutive meshes

The paired transfer matrix has the same first-order generator for every
choice of mesh in the two slots. In the mixed case the difference from
two joint fine steps is the negative square of a first-order difference.
The power estimate then gives a rate uniform in the matrix entries.
-/

@[expose] public section
noncomputable section
open MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceCouple
open TraceBrownian TraceReplica TraceTensor

private theorem split_error {A : Type*} [NormedRing A] (X Y Z : A) {M K L n : ℝ}
    (he : ‖X - (1 + Z)‖ ≤ M / n^2) (hx : ‖X - 1‖ ≤ K / n) (hy : ‖Y - 1‖ ≤ L / n) :
    ‖X*Y + Y*X - Y*Y - (1 + (Z + Z))‖ ≤ (M + M + (K^2 + (K+L)^2)) / n^2 := by
  have hxy : ‖X - Y‖ ≤ (K+L) / n := by
    rw [add_div]
    refine (norm_sub_le_norm_sub_add_norm_sub X 1 Y).trans (add_le_add hx ?_)
    rwa [norm_sub_rev]
  have hid : X*Y + Y*X - Y*Y - (1 + (Z + Z)) =
      (X - (1 + Z) + (X - (1 + Z))) + ((X-1)*(X-1) - (X-Y)*(X-Y)) := by
    noncomm_ring
  rw [hid]
  refine (norm_add_le ..).trans ((add_le_add
    ((norm_add_le ..).trans (add_le_add he he))
    ((norm_sub_le ..).trans (add_le_add (norm_mul_le_of_le hx hx)
      (norm_mul_le_of_le hxy hxy)))).trans_eq ?_)
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (D : Fin 2 → Matrix ι ι ℂ) (V : Fin 2 → Fin 3 → Matrix ι ι ℂ) (f : Fin 2 → Bool)

private theorem half_bounds :
    ∃ M K : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N →
      ‖meanStep D V (2*N) - (1 + ((2*N:ℕ):ℂ)⁻¹ • gen D V)‖ ≤ M / (N:ℝ)^2 ∧
      ‖meanStep D V (2*N) - 1‖ ≤ K / (N:ℝ) := by
  obtain ⟨M, hM, h⟩ := meanStep_error D V
  refine ⟨M, M + ‖gen D V‖, hM, fun N hN => ?_⟩
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hle : (N:ℝ) ≤ ((2*N:ℕ):ℝ) := Nat.cast_le.mpr (by omega)
  have he := (h (2*N) (by omega)).trans
    (div_le_div_of_nonneg_left hM (by positivity : 0 < (N:ℝ)^2)
      (pow_le_pow_left₀ (by positivity) hle 2))
  refine ⟨he, ?_⟩
  rw [add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (1 + ((2*N:ℕ):ℂ)⁻¹ • gen D V) _).trans
    (add_le_add (he.trans (div_le_div_of_nonneg_left hM (by positivity)
      (le_self_pow₀ hn (by decide : 2 ≠ 0)))) ?_)
  rw [add_sub_cancel_left, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hle

/-- The first-order generator is independent of the choice of mesh. -/
theorem twoMean_error :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N : ℕ, 1 ≤ N →
      ‖twoMean D V f N - (1 + (N:ℂ)⁻¹ • gen D V)‖ ≤ M / (N:ℝ)^2 := by
  by_cases hf : f 0 = true ∨ f 1 = true
  · obtain ⟨M, K, hM, h⟩ := half_bounds D V
    obtain ⟨_, L, _, h'⟩ := half_bounds (fineOnly f D) (fineOnly f V)
    refine ⟨M + M + (K^2 + (K+L)^2), by positivity, fun N hN => ?_⟩
    have he : (N:ℂ)⁻¹ = ((2*N:ℕ):ℂ)⁻¹ + ((2*N:ℕ):ℂ)⁻¹ := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_inv_rev]
      ring
    rw [twoMean_split D V f hf, he, add_smul]
    exact split_error _ _ _ (h N hN).1 (h N hN).2 (h' N hN).2
  · obtain ⟨M, hM, h⟩ := meanStep_error D V
    refine ⟨M, hM, fun N hN => ?_⟩
    rw [twoMean_coarse D V f hf N hN]
    exact h N hN

theorem prod_twoMesh (N : ℕ) (ω : Ω) (a b : Fin 2 → ι) :
    (∏ i, E (D i) (V i) (if f i then 2*N else N) ω (a i) (b i)) =
      (List.ofFn fun j => twoStep D V f N (paired N j ω)).prod a b := by
  have h := tensor_list_prod (List.ofFn fun j : Fin N =>
    fun i => factor (f i) (D i) (V i) N (paired N j ω))
  simp only [List.map_ofFn, Function.comp_def, prod_factor] at h
  exact congrArg (fun A => A a b) h

theorem twoMesh_expectation (N : ℕ) (hN : 1 ≤ N) (a b : Fin 2 → ι) :
    Integrable (fun ω => ∏ i, E (D i) (V i) (if f i then 2*N else N) ω (a i) (b i)) prob ∧
    (∫ ω, ∏ i, E (D i) (V i) (if f i then 2*N else N) ω (a i) (b i) ∂prob) =
      (twoMean D V f N ^ N) a b := by
  simp_rw [prod_twoMesh]
  exact TraceCouple.matrix_prod_expectation N _ (integrable_twoStep D V f N hN) a b

variable [Nonempty ι]

theorem twoMean_pow_error :
    ∃ C > (0:ℝ), ∀ N : ℕ, 1 ≤ N →
      ‖twoMean D V f N ^ N - exp (gen D V)‖ ≤ C / (N:ℝ) := by
  obtain ⟨M, hM, h⟩ := twoMean_error D V f
  obtain ⟨C, hC, hc⟩ := TracePower.pow_error_rate (gen D V) M hM
  exact ⟨C, hC, fun N hN => hc N hN _ (h N hN)⟩

/-- Two-slot moments with either mesh in each slot, uniformly in both multi-indices. -/
theorem twoMesh_error :
    ∃ C > (0:ℝ), ∀ N : ℕ, 1 ≤ N → ∀ a b : Fin 2 → ι,
      Integrable (fun ω => ∏ i, E (D i) (V i) (if f i then 2*N else N) ω (a i) (b i)) prob ∧
      ‖(∫ ω, ∏ i, E (D i) (V i) (if f i then 2*N else N) ω (a i) (b i) ∂prob) -
        exp (gen D V) a b‖ ≤ C / (N:ℝ) := by
  obtain ⟨C, hC, h⟩ := twoMean_pow_error D V f
  refine ⟨C, hC, fun N hN a b => ?_⟩
  obtain ⟨hi, he⟩ := twoMesh_expectation D V f N hN a b
  refine ⟨hi, ?_⟩
  rw [he, ← Matrix.sub_apply]
  exact (norm_entry_le _ _ _).trans (h N hN)

end Hubbard.TraceCouple
