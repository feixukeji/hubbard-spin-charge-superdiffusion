module

public import Hubbard.TraceRefineRate
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Almost sure convergence on integer refinements of the dyadic grid

The coarse and refined products use the same Brownian path. Their
mean-square difference is of order `1/N` for each fixed refinement
factor. Along the dyadic grids even the L² norms of the differences
are summable, so the limit agrees with the original dyadic solution.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory NormedSpace
open scoped ComplexConjugate ENNReal Matrix.Norms.L2Operator
namespace Hubbard.TraceReplica
open TraceBrownian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ) (d : ℕ) (hd : 1 ≤ d)

include hd

theorem refined_mixed_E_error (u v : Bool) :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ i j : ι,
      Integrable (fun ω => E D V (if u then d*N else N) ω i j *
        conj (E D V (if v then d*N else N) ω i j)) prob ∧
      ‖(∫ ω, E D V (if u then d*N else N) ω i j *
          conj (E D V (if v then d*N else N) ω i j) ∂prob) -
        exp (gen ![D, D.map conj] ![V, fun l => (V l).map conj])
          (fun _ => i) (fun _ => j)‖ ≤ C / (N : ℝ) := by
  by_cases hf : u = true ∨ v = true
  · obtain ⟨C, hC, h⟩ := Refine.mixed_error
      ![D, D.map conj] ![V, fun l => (V l).map conj] ![u,v] hf hd
    refine ⟨C, hC, fun N hN i j => ?_⟩
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, E_conj] using!
      h N hN (fun _ => i) (fun _ => j)
  · have hu : u = false := by cases u <;> simp_all
    have hv : v = false := by cases v <;> simp_all
    subst u v
    exact mixed_E_error D V false false

/-- The constant may depend on the fixed subdivision `d` but is uniform
in the number of coarse intervals and in the two matrix indices. -/
theorem refined_E_error :
    ∃ C > (0 : ℝ), ∀ N : ℕ, 1 ≤ N → ∀ i j : ι,
      (∫ ω, ‖E D V N ω i j - E D V (d*N) ω i j‖^2 ∂prob) ≤ C / (N : ℝ) := by
  obtain ⟨A, hA, ha⟩ := refined_mixed_E_error D V d hd false false
  obtain ⟨B, hB, hb⟩ := refined_mixed_E_error D V d hd false true
  obtain ⟨C, hC, hc⟩ := refined_mixed_E_error D V d hd true false
  obtain ⟨F, hF, hf⟩ := refined_mixed_E_error D V d hd true true
  refine ⟨(A+B)+(C+F), by positivity, fun N hN i j => ?_⟩
  have hx := ha N hN i j
  have hy := hb N hN i j
  have hz := hc N hN i j
  have hw := hf N hN i j
  simp only [Bool.false_eq_true, ite_false, ite_true] at hx hy hz hw
  have he (x y : ℂ) : ((‖x-y‖^2 : ℝ) : ℂ) =
      (x * conj x - x * conj y) - (y * conj x - y * conj y) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, sub_mul, mul_sub, mul_sub]
  have h (a b z : ℂ) : ‖a-b‖ ≤ ‖a-z‖ + ‖b-z‖ := by
    simpa only [norm_sub_rev z b] using norm_sub_le_norm_sub_add_norm_sub a z b
  rw [← Real.norm_of_nonneg (integral_nonneg (fun _ => sq_nonneg _)),
    ← Complex.norm_real, ← integral_complex_ofReal]
  simp_rw [he]
  rw [integral_sub (hx.1.sub' hy.1) (hz.1.sub' hw.1),
    integral_sub hx.1 hy.1, integral_sub hz.1 hw.1]
  simp only [add_div]
  exact (norm_sub_le ..).trans (add_le_add ((h _ _ _).trans (add_le_add hx.2 hy.2))
    ((h _ _ _).trans (add_le_add hz.2 hw.2)))

theorem ae_summable_refinement (i j : ι) :
    ∀ᵐ ω ∂prob, Summable fun k : ℕ => ‖E D V (2^k) ω i j - E D V (d*2^k) ω i j‖ := by
  obtain ⟨C, hC, hc⟩ := refined_E_error D V d hd
  let f := fun (k : ℕ) (ω : Ω) => E D V (2^k) ω i j - E D V (d*2^k) ω i j
  let r := Real.sqrt (1/2)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have hg := (summable_geometric_of_lt_one hr.le hr').mul_left (Real.sqrt C)
  have ht : ∑' k, eLpNorm (f k) 2 prob < ∞ := by
    refine lt_of_le_of_lt (tsum_le_tsum fun k => ?_) hg.tsum_ofReal_lt_top
    have hn : 1 ≤ d*2^k := Nat.mul_pos hd (by positivity)
    have hi : MemLp (f k) 2 prob := (memLp_dyadic_E D V k i j).sub (memLp_E D V _ hn i j)
    rw [hi.eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
    refine ENNReal.ofReal_le_ofReal ((Real.sqrt_le_left (by positivity)).mpr ?_)
    rw [mul_pow, Real.sq_sqrt hC.le, pow_right_comm r k 2,
      show r^2 = 1 / 2 from Real.sq_sqrt (by norm_num), one_div, inv_pow, ← div_eq_mul_inv]
    simpa only [f, Nat.cast_pow, Nat.cast_ofNat] using
      hc (2^k) (show 0 < (2 : ℕ)^k by positivity) i j
  exact summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ℝ≥0∞) ≤ 2) ht.ne

/-- Every fixed positive integer refinement has the original dyadic limit. -/
theorem ae_tendsto_refined :
    ∀ᵐ ω ∂prob, ∀ i j : ι, Tendsto (fun k : ℕ => E D V (d*2^k) ω i j)
      atTop (𝓝 (solution D V ω i j)) := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [ae_tendsto_solution_entry D V i j, ae_summable_refinement D V d hd i j]
    with ω hω hs
  have ht : Tendsto (fun k : ℕ => E D V (2^k) ω i j - E D V (d*2^k) ω i j) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hs.tendsto_atTop_zero
  simpa only [sub_sub_cancel, sub_zero] using hω.sub ht

omit hd in
/-- A single full-measure event also works for all integer refinements
simultaneously, with convergence of the whole matrix. -/
theorem ae_tendsto_all_refinements :
    ∀ᵐ ω ∂prob, ∀ d : ℕ, 1 ≤ d →
      Tendsto (fun k : ℕ => E D V (d*2^k) ω) atTop (𝓝 (solution D V ω)) := by
  refine ae_all_iff.mpr fun d => ?_
  by_cases h : 1 ≤ d
  · filter_upwards [ae_tendsto_refined D V d h] with ω hω _
    exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hω i j
  · exact Filter.Eventually.of_forall fun _ hd => (h hd).elim

end Hubbard.TraceReplica
