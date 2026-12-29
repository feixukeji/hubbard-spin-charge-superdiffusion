module

public import Hubbard.TraceUniformMixed
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# L² continuity of the Brownian matrix solution in its coefficients

The mixed moments yield entrywise convergence in mean square. Summing
over matrix units upgrades it to the operator norm and thus also to
convergence in measure on the original probability space.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceReplica
open TraceBrownian

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {Dn : ℕ → Matrix ι ι ℂ} {Vn : ℕ → Fin 3 → Matrix ι ι ℂ}
  {D : Matrix ι ι ℂ} {V : Fin 3 → Matrix ι ι ℂ}

theorem tendsto_lpNorm_solution_entry_sub
    (hd : Tendsto Dn atTop (𝓝 D)) (hv : Tendsto Vn atTop (𝓝 V)) (i j : ι) :
    Tendsto (fun n => lpNorm
      (fun ω => solution (Dn n) (Vn n) ω i j - solution D V ω i j) 2 prob) atTop (𝓝 0) := by
  have he (n : ℕ) : lpNorm (fun ω => solution (Dn n) (Vn n) ω i j - solution D V ω i j) 2 prob =
      Real.sqrt (∫ ω, ‖solution (Dn n) (Vn n) ω i j - solution D V ω i j‖^2 ∂prob) := by
    have hm := (memLp_solution (Dn n) (Vn n) i j).sub (memLp_solution D V i j)
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0) (by finiteness)
      (show AEStronglyMeasurable
        (fun ω => solution (Dn n) (Vn n) ω i j - solution D V ω i j) prob
        from hm.aestronglyMeasurable)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div]
  simp_rw [he]
  simpa only [Real.sqrt_zero] using (tendsto_integral_solution_sub_sq hd hv i j).sqrt

/-- Strong L² continuity for the entire matrix in the Hilbert space operator norm. -/
theorem tendsto_lpNorm_solution_sub
    (hd : Tendsto Dn atTop (𝓝 D)) (hv : Tendsto Vn atTop (𝓝 V)) :
    Tendsto (fun n => lpNorm (solution (Dn n) (Vn n) - solution D V) 2 prob)
      atTop (𝓝 0) := by
  let F := fun n => solution (Dn n) (Vn n) - solution D V
  have he (n : ℕ) (i j : ι) : MemLp (fun ω => F n ω i j) 2 prob :=
    (memLp_solution (Dn n) (Vn n) i j).sub (memLp_solution D V i j)
  have ht (i j : ι) : Tendsto (fun n => ‖Matrix.single i j (1:ℂ)‖ *
      lpNorm (fun ω => F n ω i j) 2 prob) atTop (𝓝 0) := by
    simpa only [F, Pi.sub_apply, Matrix.sub_apply, mul_zero] using
      (tendsto_lpNorm_solution_entry_sub hd hv i j).const_mul ‖Matrix.single i j (1:ℂ)‖
  refine squeeze_zero (fun _ => lpNorm_nonneg)
    (fun n => (matrix_memLp_lpNorm_le (F n) (by norm_num) (he n)).2) ?_
  simpa only [sum_const_zero] using
    tendsto_finsetSum univ (fun i _ => tendsto_finsetSum univ (fun j _ => ht i j))

theorem tendstoInMeasure_solution
    (hd : Tendsto Dn atTop (𝓝 D)) (hv : Tendsto Vn atTop (𝓝 V)) :
    TendstoInMeasure prob (fun n => solution (Dn n) (Vn n)) atTop (solution D V) := by
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
  have h := ENNReal.tendsto_ofReal (tendsto_lpNorm_solution_sub hd hv)
  simpa only [ENNReal.ofReal_zero, fun n => ofReal_lpNorm
    ((memLp_solution_matrix_two (Dn n) (Vn n)).sub (memLp_solution_matrix_two D V))] using h

end Hubbard.TraceReplica
