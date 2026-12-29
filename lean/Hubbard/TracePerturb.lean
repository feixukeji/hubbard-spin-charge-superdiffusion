module

public import Hubbard.TracePerturbBlock

/-!
# Dyadic Euler convergence with varying matrix coefficients

The perturbation on a fixed mesh is controlled by the coefficient
distance, uniformly in the mesh. The remaining term is the dyadic
error at the limiting coefficients. Summing over the matrix units
gives convergence in the Hilbert space operator norm.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceReplica
open TraceBrownian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem memLp_E_matrix (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)
    (N : ℕ) (hN : 0 < N) : MemLp (E D V N) 2 prob :=
  (matrix_memLp_lpNorm_le _ (by norm_num : (1:ℝ≥0∞) ≤ 2) (memLp_E D V N hN)).1

theorem memLp_dyadic_E_matrix (Dn : ℕ → Matrix ι ι ℂ) (Vn : ℕ → Fin 3 → Matrix ι ι ℂ)
    (k : ℕ) : MemLp (E (Dn k) (Vn k) (2^k)) 2 prob :=
  memLp_E_matrix _ _ _ (by positivity)

variable {D : Matrix ι ι ℂ} {V : Fin 3 → Matrix ι ι ℂ}
  {Dn : ℕ → Matrix ι ι ℂ} {Vn : ℕ → Fin 3 → Matrix ι ι ℂ}

theorem tendsto_lpNorm_E_sub_solution_entry
    (hd : Tendsto Dn atTop (𝓝 D)) (hv : Tendsto Vn atTop (𝓝 V)) (i j : ι) :
    Tendsto (fun k : ℕ => lpNorm
      (fun ω => E (Dn k) (Vn k) (2^k) ω i j - solution D V ω i j) 2 prob) atTop (𝓝 0) := by
  let M := ‖D‖ + ‖V‖ + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (by positivity)
  have hD : ‖D‖ < M := (le_add_of_nonneg_right (norm_nonneg V)).trans_lt (lt_add_one _)
  have hV : ‖V‖ < M := (le_add_of_nonneg_left (norm_nonneg D)).trans_lt (lt_add_one _)
  obtain ⟨C,_,hc⟩ := uniform_lpNorm_E_sub_entry (ι := ι) M hM
  have hdist := ((tendsto_iff_norm_sub_tendsto_zero.mp hd).add
    (tendsto_iff_norm_sub_tendsto_zero.mp hv)).mul_const C
  have hfixed : Tendsto (fun k : ℕ => lpNorm
      (fun ω => E D V (2^k) ω i j - solution D V ω i j) 2 prob) atTop (𝓝 0) := by
    simpa only [Function.comp_def,toReal_eLpNorm,ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_solution_L2 D V i j)
  have ht := hdist.add hfixed
  rw [zero_add,zero_mul,zero_add] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) ?_ ht
  filter_upwards [hd.norm.eventually (gt_mem_nhds hD),hv.norm.eventually (gt_mem_nhds hV)]
    with k hk hl
  let f := fun ω => E (Dn k) (Vn k) (2^k) ω i j
  let g := fun ω => E D V (2^k) ω i j
  let h := fun ω => solution D V ω i j
  have hfg : MemLp (f-g) 2 prob :=
    (memLp_dyadic_E (Dn k) (Vn k) k i j).sub (memLp_dyadic_E D V k i j)
  change lpNorm (f-h) 2 prob ≤ _
  rw [← sub_add_sub_cancel f g h]
  exact (lpNorm_add_le hfg (by norm_num)).trans (add_le_add
    (hc D V (Dn k) (Vn k) hD.le hV.le (le_of_lt hk) (le_of_lt hl) (2^k) (by positivity) i j)
    le_rfl)

theorem tendsto_lpNorm_E_sub_solution
    (hd : Tendsto Dn atTop (𝓝 D)) (hv : Tendsto Vn atTop (𝓝 V)) :
    Tendsto (fun k : ℕ => lpNorm (E (Dn k) (Vn k) (2^k) - solution D V) 2 prob)
      atTop (𝓝 0) := by
  let F := fun k : ℕ => E (Dn k) (Vn k) (2^k) - solution D V
  have hm (k : ℕ) (i j : ι) : MemLp (fun ω => F k ω i j) 2 prob :=
    (memLp_dyadic_E (Dn k) (Vn k) k i j).sub (memLp_solution D V i j)
  have ht (i j : ι) : Tendsto (fun k => ‖Matrix.single i j (1:ℂ)‖ *
      lpNorm (fun ω => F k ω i j) 2 prob) atTop (𝓝 0) := by
    simpa only [F,Pi.sub_apply,Matrix.sub_apply,mul_zero] using
      (tendsto_lpNorm_E_sub_solution_entry hd hv i j).const_mul ‖Matrix.single i j (1:ℂ)‖
  refine squeeze_zero (fun _ => lpNorm_nonneg)
    (fun k => (matrix_memLp_lpNorm_le (F k) (by norm_num) (hm k)).2) ?_
  simpa only [sum_const_zero] using
    tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun j _ => ht i j))

/-- The coefficients may vary with the dyadic mesh at any rate. -/
theorem tendsto_eLpNorm_E_sub_solution
    (hd : Tendsto Dn atTop (𝓝 D)) (hv : Tendsto Vn atTop (𝓝 V)) :
    Tendsto (fun k : ℕ => eLpNorm (E (Dn k) (Vn k) (2^k) - solution D V) 2 prob)
      atTop (𝓝 0) := by
  have ht := ENNReal.tendsto_ofReal (tendsto_lpNorm_E_sub_solution hd hv)
  simpa only [ENNReal.ofReal_zero,fun k => ofReal_lpNorm
    ((memLp_dyadic_E_matrix Dn Vn k).sub (memLp_solution_matrix_two D V))] using ht

theorem perturbed_E_L2 (hd : Tendsto Dn atTop (𝓝 D)) (hv : Tendsto Vn atTop (𝓝 V)) :
    Tendsto (fun k : ℕ => eLpNorm (E (Dn k) (Vn k) (2^k) - solution D V) 2 prob)
      atTop (𝓝 0) ∧ ∀ k : ℕ, MemLp (E (Dn k) (Vn k) (2^k)) 2 prob :=
  ⟨tendsto_eLpNorm_E_sub_solution hd hv,memLp_dyadic_E_matrix Dn Vn⟩

end Hubbard.TraceReplica
