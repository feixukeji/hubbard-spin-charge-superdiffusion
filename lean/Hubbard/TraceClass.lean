module

public import Hubbard.TraceClassSignal
public import Hubbard.TraceClassDyadic

/-! # Classical tests and the choice of the first dyadic scale -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Hubbard.Paper
open TraceBrownian TraceSystem TraceBudget

/-- The classical lemma, on a single Brownian probability space for all radii. -/
theorem classical_tests :
    Tendsto (fun r : ℝ => ∫ ω, m ω * deriv (fun t => f r t ω) 0 ∂prob) atTop (𝓝 (2/3)) ∧
    ∃ C > (0:ℝ), ∀ j k : ℕ, 1 ≤ j →
      MemLp (fun ω => ∑ i ∈ Finset.range k, f (2^(j+i)) 0 ω) 4 prob ∧
      lpNorm (fun ω => ∑ i ∈ Finset.range k, f (2^(j+i)) 0 ω) 4 prob ≤ C * Real.sqrt k := by
  obtain ⟨C,hc,h⟩ := dyadic_bound
  refine ⟨TraceRank.response_limit,C,hc,fun j k hj =>
    ⟨memLp_finsetSum _ (fun _ _ => memLp_f _),?_⟩⟩
  rcases k with _|k
  · simp
  · simpa only [dyadicSum,dyad,Finset.sum_fn] using h j (k+1) hj (by omega)

end Hubbard.Paper

namespace Hubbard.TraceBudget
open TraceBrownian TraceSystem

theorem polySignal_limit : Tendsto polySignal atTop (𝓝 (2/3)) := by
  simpa using signal_limit.add TraceRank.response_limit

theorem totalSignal_lower :
    ∃ j : ℕ, 1 ≤ j ∧ ∀ k : ℕ, (k:ℝ)/3 ≤ totalSignal j k := by
  have ht := polySignal_limit.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  obtain ⟨j,hj⟩ := eventually_atTop.1 ((ht.eventually
    (lt_mem_nhds (by norm_num : (1:ℝ)/3 < 2/3))).and (eventually_ge_atTop 1))
  have h := (hj j le_rfl).2
  refine ⟨j,h,fun k => ?_⟩
  rw [totalSignal_eq h]
  have he (i : ℕ) (_ : i ∈ Finset.range k) :
      1/3 ≤ polySignal (dyad j i) := (hj (j+i) (Nat.le_add_right ..)).1.le
  exact le_trans (by simp [div_eq_mul_inv]) (Finset.sum_le_sum he)

theorem totalVariance_upper :
    ∃ M ≥ (0:ℝ), ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → totalVariance j k ≤ M*k := by
  obtain ⟨C,_,h⟩ := dyadic_bound
  refine ⟨(lpNorm m 4 prob * (C+2))^2,sq_nonneg _,?_⟩
  intro j k hj hk
  have hs : 1 ≤ Real.sqrt k := Real.one_le_sqrt.mpr (by exact_mod_cast hk)
  refine (variance_bound hj k).trans ?_
  rw [← Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k),← mul_pow,mul_assoc]
  exact pow_le_pow_left₀ (mul_nonneg lpNorm_nonneg (add_nonneg lpNorm_nonneg (by norm_num)))
    (mul_le_mul_of_nonneg_left (by linarith [h j k hj hk]) lpNorm_nonneg) _

end Hubbard.TraceBudget
