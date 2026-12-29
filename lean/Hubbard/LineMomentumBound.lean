module

public import Hubbard.LineGibbsClustering
public import Hubbard.LineMomentumMean

/-!
# Momentum bounds in terms of the length of the support

The overlap interval contributes a term linear in the diameter. On both
sides the geometric tails have a common sum independent of the observable,
its position and the momentum. The first bound uses the Gibbs norm of
the original observable. The operator-norm estimate follows by contraction.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open CARTrace

variable (p : Model)

/-- Exact sum of the two geometric tails with a plateau of diameter d
on each half-line. The origin is counted just once. -/
theorem hasSum_interval_rate (d : ℕ) :
    HasSum (fun x : ℤ => rate p ^ (x.natAbs - d))
      (((1 - rate p)⁻¹ + d) + ((1 - rate p)⁻¹ + d) - 1) := by
  have hgeom := hasSum_geometric_of_lt_one (rate_pos p).le (rate_lt_one p)
  have hs : HasSum (fun n : ℕ => rate p ^ (n-d)) ((1 - rate p)⁻¹ + d) := by
    have hc : ∑ i ∈ Finset.range d, rate p ^ (i-d) = d := by
      calc
        _ = ∑ _i ∈ Finset.range d, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Nat.sub_eq_zero_of_le (Finset.mem_range.mp hi).le, pow_zero]
        _ = d := by simp
    rw [← hc, ← hasSum_nat_add_iff d]
    simpa only [Nat.add_sub_cancel] using hgeom
  have h1 : HasSum (fun n : ℕ => rate p ^ ((n:ℤ).natAbs - d)) ((1-rate p)⁻¹+d) := by
    simpa using hs
  have h2 : HasSum (fun n : ℕ => rate p ^ ((-(n:ℤ)).natAbs - d)) ((1-rate p)⁻¹+d) := by
    simpa using hs
  simpa only [Int.natAbs_zero, Nat.zero_sub, pow_zero] using
    HasSum.of_nat_of_neg (f := fun x : ℤ => rate p ^ (x.natAbs - d)) h1 h2

/-- Model-dependent factor, uniform over momenta and intervals. -/
def momentumBound : ℝ := 4 * (1 - rate p)⁻¹

theorem momentumBound_pos : 0 < momentumBound p := by
  have h := sub_pos.mpr (rate_lt_one p)
  unfold momentumBound
  positivity

theorem interval_rate_le (d : ℕ) :
    (((1 - rate p)⁻¹ + d) + ((1 - rate p)⁻¹ + d) - 1) * 2 ≤
      momentumBound p * (d + 1 : ℝ) := by
  have hl : 1 ≤ (1 - rate p)⁻¹ := by
    rw [← one_div, le_div_iff₀ (sub_pos.mpr (rate_lt_one p))]
    linarith [rate_pos p]
  unfold momentumBound
  linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) d)]

variable {l r : ℤ} {a b : ChainAlg}

theorem summable_chainCov_Icc (ha : a ∈ alg annihilate (Set.Icc l r))
    (hb : b ∈ alg annihilate (Set.Icc l r)) :
    Summable (fun x : ℤ => chainCov p (star a) (translate x b)) :=
  Summable.of_norm_bounded
    ((hasSum_interval_rate p (r-l).natAbs).summable.mul_right (2 * stateNorm p a * stateNorm p b))
    (chainCov_Icc_inner p ha hb)

theorem tsum_norm_chainCov_inner_le (ha : a ∈ alg annihilate (Set.Icc l r))
    (hb : b ∈ alg annihilate (Set.Icc l r)) :
    (∑' x : ℤ, ‖chainCov p (star a) (translate x b)‖) ≤
      momentumBound p * ((r-l).natAbs + 1 : ℝ) * (stateNorm p a * stateNorm p b) := by
  have hs := (hasSum_interval_rate p (r-l).natAbs).mul_right (2 * stateNorm p a * stateNorm p b)
  have ht := (summable_chainCov_Icc p ha hb).norm
  refine (ht.tsum_le_tsum (chainCov_Icc_inner p ha hb) hs.summable).trans ?_
  rw [hs.tsum_eq, mul_assoc 2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (interval_rate_le p _)
    (mul_nonneg (stateNorm_nonneg p a) (stateNorm_nonneg p b))

theorem tsum_norm_chainCov_stateNorm_le (ha : a ∈ alg annihilate (Set.Icc l r)) :
    (∑' x : ℤ, ‖chainCov p (star a) (translate x a)‖) ≤
      momentumBound p * ((r-l).natAbs + 1 : ℝ) * stateNorm p a ^ 2 := by
  rw [sq]
  exact tsum_norm_chainCov_inner_le p ha ha

theorem tsum_norm_chainCov_le (ha : a ∈ alg annihilate (Set.Icc l r)) :
    (∑' x : ℤ, ‖chainCov p (star a) (translate x a)‖) ≤
      momentumBound p * ((r-l).natAbs + 1 : ℝ) * ‖a‖ ^ 2 := by
  have hp := momentumBound_pos p
  exact (tsum_norm_chainCov_stateNorm_le p ha).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (stateNorm_nonneg p a) (stateNorm_le p a) 2) (by positivity))

theorem norm_tsum_phase_chainCov_inner_le (k : ℝ) (ha : a ∈ alg annihilate (Set.Icc l r))
    (hb : b ∈ alg annihilate (Set.Icc l r)) :
    ‖∑' x : ℤ, phase k x * chainCov p (star a) (translate x b)‖ ≤
      momentumBound p * ((r-l).natAbs + 1 : ℝ) * (stateNorm p a * stateNorm p b) := by
  refine (norm_tsum_le_tsum_norm (summable_phase_mul k (summable_chainCov_Icc p ha hb)).norm).trans ?_
  simp only [norm_mul, norm_phase, one_mul]
  exact tsum_norm_chainCov_inner_le p ha hb

theorem norm_tsum_phase_chainCov_stateNorm_le (k : ℝ)
    (ha : a ∈ alg annihilate (Set.Icc l r)) :
    ‖∑' x : ℤ, phase k x * chainCov p (star a) (translate x a)‖ ≤
      momentumBound p * ((r-l).natAbs + 1 : ℝ) * stateNorm p a ^ 2 := by
  rw [sq]
  exact norm_tsum_phase_chainCov_inner_le p k ha ha

theorem norm_tsum_phase_chainCov_le (k : ℝ) (ha : a ∈ alg annihilate (Set.Icc l r)) :
    ‖∑' x : ℤ, phase k x * chainCov p (star a) (translate x a)‖ ≤
      momentumBound p * ((r-l).natAbs + 1 : ℝ) * ‖a‖ ^ 2 := by
  have hp := momentumBound_pos p
  exact (norm_tsum_phase_chainCov_stateNorm_le p k ha).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (stateNorm_nonneg p a) (stateNorm_le p a) 2) (by positivity))

end Hubbard.Line