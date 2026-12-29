module

public import Hubbard.LineYangianCutoff

/-!
# Existence of the infinite-chain Yangian overlap

An absolutely convergent series identifies the limit of the smooth
cutoffs. The error is exponentially small already in the complex
ordinary Gibbs inner product.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line

variable (p : Model) {R : ℕ}

def yangianCoeff (i : ℕ) : ℂ := inner ℂ (lineCurrent p .spin 0) (yangianC p (i+1))

def cutY_overlap : ℂ :=
  (∑' i : ℕ, yangianCoeff p i) +
    (1 / (p.U:ℂ)) * inner ℂ (lineCurrent p .spin 0) (lineCurrent p .spin 0)

theorem norm_yangianCoeff (hR : 36 ≤ R) (i : ℕ) :
    ‖yangianCoeff p (i+R)‖ ≤
      bandRate p ^ i * (bandRate p ^ R * bandMass p * 260) := by
  have h := current_yangianC p (m := i+R+1) (t := 0) (by omega) (by simp; positivity)
  rw [modeFlow_zero] at h
  have hp := bandMass_pos p
  refine h.trans ?_
  rw [← mul_assoc,← mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (bandRate_pos p).le (bandRate_lt_one p).le (by omega))
      hp.le) (by norm_num)

theorem summable_yangianCoeff : Summable (yangianCoeff p) :=
  (summable_nat_add_iff 36).mp <| Summable.of_norm_bounded
    ((hasSum_geometric_of_lt_one (bandRate_pos p).le (bandRate_lt_one p)).summable.mul_right _)
      (norm_yangianCoeff p le_rfl)

theorem cutY_overlap_error (hR : 36 ≤ R) :
    ‖inner ℂ (lineCurrent p .spin 0) (cutY p R) - cutY_overlap p‖ ≤
      bandRate p ^ R * ((1-bandRate p)⁻¹ * bandMass p * 520) := by
  let f (i : ℕ) := yangianCutoff R (i+1) * yangianCoeff p i
  have hR' : 0 < R := by omega
  have hs : Summable f := Summable.of_norm_bounded (summable_yangianCoeff p).norm
    fun i => by
      unfold f
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_yangianCutoff ..)
  have he : (∑' i, f i) = ∑ i ∈ Finset.range (2*R), f i := by
    apply tsum_eq_sum
    intro i hi
    rw [Finset.mem_range] at hi
    unfold f
    rw [yangianCutoff_zero hR' (by omega),zero_mul]
  have hbase : inner ℂ (lineCurrent p .spin 0) (cutY p R) - cutY_overlap p =
      ∑' i, (f i - yangianCoeff p i) := by
    rw [hs.tsum_sub (summable_yangianCoeff p),he,cutY,yangianY,cutY_overlap,inner_add_right,
      inner_smul_right,inner_sum,yangianCutoff_one hR' hR',add_sub_add_right_eq_sub]
    simp only [inner_smul_right,f,yangianCoeff]
  have hzero : ∑ i ∈ Finset.range R, (f i - yangianCoeff p i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    unfold f
    rw [yangianCutoff_one hR' (Finset.mem_range.mp hi),one_mul,sub_self]
  have hh := hs.sub (summable_yangianCoeff p)
  rw [hbase, ← hh.sum_add_tsum_nat_add R, hzero,zero_add]
  have hg := (hasSum_geometric_of_lt_one (bandRate_pos p).le (bandRate_lt_one p)).mul_right
    (2 * (bandRate p ^ R * bandMass p * 260))
  have ht := ((summable_nat_add_iff R).mpr hh).norm
  refine (norm_tsum_le_tsum_norm ht).trans ((ht.tsum_le_tsum ?_ hg.summable).trans_eq ?_)
  · intro i
    have hf : ‖f (i+R)‖ ≤ ‖yangianCoeff p (i+R)‖ := by
      unfold f
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_yangianCutoff ..)
    have hi := norm_yangianCoeff p hR i
    exact ((norm_sub_le _ _).trans (add_le_add (hf.trans hi) hi)).trans_eq (by ring)
  · rw [hg.tsum_eq]
    ring

theorem tendsto_cutY_overlap :
    Tendsto (fun R => inner ℂ (lineCurrent p .spin 0) (cutY p R)) atTop (𝓝 (cutY_overlap p)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (bandRate_pos p).le
    (bandRate_lt_one p)).mul_const ((1-bandRate p)⁻¹ * bandMass p * 520)
  rw [zero_mul] at ht
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 36).mono fun _ h => cutY_overlap_error p h) ht

end Hubbard.Line