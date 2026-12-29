module

public import Hubbard.CubicPair
public import Hubbard.LineSeparated

/-!
# Exponential control of the paired current coefficient

The covariance is kept signed throughout. Its full complex sum is the
real susceptibility by positivity of the momentum inner product.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace Hubbard.Line.Cubic

variable (p : Model) {θ : ℝ → ℝ} {ℓ : ℝ} {m : ℕ}

theorem cov_sum : HasSum (densityPair p .spin) (susceptibility p .spin : ℂ) := by
  have h : ∑' r, densityPair p .spin r = (susceptibility p .spin : ℂ) := by
    rw [susceptibility_norm_sq,Complex.ofReal_pow]
    let v := vector p 0 (local_mem_span p (densityAt_local .spin 0))
    have he : inner ℂ v v = (‖v‖:ℂ) ^ 2 := inner_self_eq_norm_sq_to_K v
    rw [← he]
    unfold v
    rw [inner_vector]
    change _ = momentumPair p 0 (densityOp .spin 0) (densityOp .spin 0)
    simp only [densityPair,momentumPair,pairAt,star_densityOp,translate_densityOp,
      zero_add,phase_zero_left,one_mul]
  exact h ▸ (summable_cov p).hasSum

def pairCov (r : ℤ) := densityPair p .spin r + densityPair p .spin (r-1)

theorem pairCov_sum : HasSum (pairCov p) (2 * (susceptibility p .spin : ℂ)) := by
  have h : HasSum (fun r : ℤ => densityPair p .spin (r-1)) (susceptibility p .spin : ℂ) := by
    rw [← (Equiv.addRight (1:ℤ)).hasSum_iff]
    simpa [Function.comp_def] using cov_sum p
  rw [two_mul]
  exact (cov_sum p).add h

def pairBound := 8 + 8 * (rate p)⁻¹

theorem pairBound_pos : 0 < pairBound p := by
  have h := rate_pos p
  unfold pairBound
  positivity

theorem pairCov_bound (r : ℤ) :
    ‖pairCov p r‖ ≤ pairBound p * rate p ^ r.natAbs := by
  have h : rate p ^ (r-1).natAbs ≤ (rate p)⁻¹ * rate p ^ r.natAbs := by
    rw [le_inv_mul_iff₀ (rate_pos p), ← pow_succ']
    exact pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le (by omega)
  refine (norm_add_le _ _).trans ((add_le_add (densityPair_bound p .spin r)
    ((densityPair_bound p .spin (r-1)).trans (mul_le_mul_of_nonneg_left h (by norm_num)))).trans ?_)
  unfold pairBound
  exact le_of_eq (by ring)

theorem weight_error (hθ : Cutoff θ) (hm : (m:ℝ)+1 ≤ ℓ) (r : ℤ) :
    ‖((bondWeight θ ℓ r : ℂ)-1) * pairCov p r‖ ≤
      bandRate p ^ m * bandRate p ^ r.natAbs * (2 * pairBound p) := by
  have hp := bandRate_pos p
  have hb := pairBound_pos p
  by_cases hr : r.natAbs ≤ m
  · have hh : |(r:ℝ)| ≤ ℓ-1 := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact (Nat.cast_le.mpr hr).trans (by linarith)
    rw [bondWeight_one hθ (by linarith [Nat.cast_nonneg (α := ℝ) m]) r hh]
    simp only [Complex.ofReal_one,sub_self,zero_mul,norm_zero]
    positivity
  have he : rate p ^ r.natAbs ≤ bandRate p ^ m * bandRate p ^ r.natAbs := by
    rw [← pow_add]
    exact (rate_le_bandRate p _).trans
      (pow_le_pow_of_le_one hp.le (bandRate_lt_one p).le (by omega))
  have hw : ‖(bondWeight θ ℓ r : ℂ)-1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,norm_one]
    linarith [bondWeight_le hθ ℓ r]
  rw [norm_mul]
  refine (mul_le_mul hw ((pairCov_bound p r).trans (mul_le_mul_of_nonneg_left he hb.le))
    (norm_nonneg _) (by norm_num)).trans ?_
  exact le_of_eq (by ring)

/-- A model-dependent prefactor, uniform in the choice of cutoff. -/
def tailCost := ‖scale p‖ * (bandMass p * (2 * pairBound p))

theorem tailCost_nonneg : 0 ≤ tailCost p := by
  have h := bandMass_pos p
  have h' := pairBound_pos p
  unfold tailCost
  positivity

theorem coefficient_error (hθ : Cutoff θ) (hm : (m:ℝ)+1 ≤ ℓ) :
    ‖coefficient p θ ℓ - 1‖ ≤ tailCost p * bandRate p ^ m := by
  have hl : 0 < ℓ := by linarith [Nat.cast_nonneg (α := ℝ) m]
  let f := fun r => (bondWeight θ ℓ r:ℂ) * pairCov p r
  have h : HasSum f (∑ r ∈ offsets ℓ, f r) := by
    apply hasSum_sum_of_ne_finset_zero
    intro r hr
    have hz : bondWeight θ ℓ r = 0 := by
      by_contra hn
      exact hr (weight_mem hθ hl r hn)
    simp [f,hz]
  have hd := h.sub (pairCov_sum p)
  have hs := ((hasSum_bandRate p).mul_left (bandRate p ^ m)).mul_right (2 * pairBound p)
  have he : ‖(∑ r ∈ offsets ℓ, f r) - 2 * (susceptibility p .spin : ℂ)‖ ≤
      bandRate p ^ m * bandMass p * (2 * pairBound p) := by
    rw [← hd.tsum_eq, ← hs.tsum_eq]
    refine (norm_tsum_le_tsum_norm hd.summable.norm).trans
      (hd.summable.norm.tsum_le_tsum ?_ hs.summable)
    intro r
    simpa only [sub_mul,one_mul,f] using weight_error p hθ hm r
  change ‖scale p * (∑ r ∈ offsets ℓ, f r) - 1‖ ≤ _
  have hn : scale p * (2 * (susceptibility p .spin : ℂ)) = 1 :=
    (mul_comm _ _).trans (normalizer p)
  rw [← hn,← mul_sub,norm_mul]
  refine (mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_
  unfold tailCost
  exact le_of_eq (by ring)

theorem coefficient_limit (hθ : Cutoff θ) :
    Tendsto (fun n : ℕ => coefficient p θ ((n:ℝ)+1)) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => coefficient_error p hθ (m := n) le_rfl) ?_
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (bandRate_pos p).le (bandRate_lt_one p)).const_mul (tailCost p)

end Hubbard.Line.Cubic
