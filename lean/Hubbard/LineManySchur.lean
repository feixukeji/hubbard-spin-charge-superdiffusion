module

public import Hubbard.LineBandProduct

/-!
# Finite Schur estimates for many-body observables on the infinite line

The Hermitian covariance exchanges column and row bounds. An absolutely
summable displacement series for each pair suffices for the finite
quadratic expansion, including products outside the single-orbit span.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Many

variable {ι : Type*}

/-- The finite Schur test with equal row and column majorants. -/
theorem schur_matrix (s : Finset ι) (f : ι → ℂ) (H : ι → ι → ℂ) {K : ℝ}
    (hs : ∀ i j, ‖H i j‖ = ‖H j i‖)
    (h : ∀ i ∈ s, (∑ j ∈ s, ‖H i j‖) ≤ K) :
    ‖∑ i ∈ s, ∑ j ∈ s, star (f i) * f j * H i j‖ ≤ K * ∑ i ∈ s, ‖f i‖ ^ 2 := by
  let g := fun i j => ‖H i j‖ * ‖f i‖^2
  have hr : (∑ i ∈ s, ∑ j ∈ s, g i j) ≤ K * ∑ i ∈ s, ‖f i‖^2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [g, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
  have hb (i j : ι) : ‖star (f i) * f j * H i j‖ ≤ (g i j + g j i)/2 := by
    rw [norm_mul, norm_mul, norm_star]
    unfold g
    rw [hs j i]
    linarith [mul_nonneg (norm_nonneg (H i j)) (sq_nonneg (‖f i‖ - ‖f j‖))]
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, (g i j + g j i)/2 := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hb i j))
    _ = ∑ i ∈ s, ∑ j ∈ s, g i j := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun i j => g j i)]
      ring
    _ ≤ _ := hr

variable (p : Model)

theorem pairAt_sum_smul (s : Finset ι) (f : ι → ℂ) (A : ι → ChainAlg) (z : ℤ) :
    pairAt p (∑ i ∈ s, f i • A i) (∑ i ∈ s, f i • A i) z =
      ∑ i ∈ s, ∑ j ∈ s, star (f i) * f j * pairAt p (A i) (A j) z := by
  rw [pairAt, map_sum, chainCov_finset_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_smul, map_smul, chainCov_smul_smul]
  rfl

theorem schur_at (k : ℝ) (s : Finset ι) (f : ι → ℂ) (A : ι → ChainAlg) {K : ℝ}
    (hsum : ∀ i ∈ s, ∀ j ∈ s, Summable (pairAt p (A i) (A j)))
    (h : ∀ i ∈ s, (∑ j ∈ s, ‖momentumPair p k (A i) (A j)‖) ≤ K) :
    momentumNorm p k (∑ i ∈ s, f i • A i)^2 ≤ K * ∑ i ∈ s, ‖f i‖^2 := by
  let X := ∑ i ∈ s, f i • A i
  have hX : Summable (pairAt p X X) := by
    rw [show pairAt p X X = _ from funext (pairAt_sum_smul p s f A)]
    exact (hasSum_sum fun i hi => hasSum_sum fun j hj =>
      (hsum i hi j hj).hasSum.mul_left (star (f i) * f j)).summable
  have he : momentumPair p k X X =
      ∑ i ∈ s, ∑ j ∈ s, star (f i) * f j * momentumPair p k (A i) (A j) := by
    let g := fun z => ∑ i ∈ s, ∑ j ∈ s,
      star (f i) * f j * (phase k z * pairAt p (A i) (A j) z)
    have hg : HasSum g (∑ i ∈ s, ∑ j ∈ s, star (f i) * f j *
        momentumPair p k (A i) (A j)) :=
      hasSum_sum fun i hi => hasSum_sum fun j hj =>
        (summable_phase_mul k (hsum i hi j hj)).hasSum.mul_left _
    rw [momentumPair, ← hg.tsum_eq]
    refine tsum_congr fun z => ?_
    rw [show pairAt p X X z = _ from pairAt_sum_smul p s f A z]
    simp only [g, Finset.mul_sum, mul_left_comm (phase k z)]
  have hb := Complex.re_le_norm (momentumPair p k X X)
  nth_rw 1 [momentumPair_eq_sq hX] at hb
  rw [Complex.ofReal_re, he] at hb
  refine hb.trans (schur_matrix s f (fun i j => momentumPair p k (A i) (A j)) ?_ h)
  intro i j
  rw [← momentumPair_star p k (A i) (A j), norm_star]

theorem schur (s : Finset ι) (f : ι → ℂ) (A : ι → ChainAlg) {K : ℝ}
    (hsum : ∀ i ∈ s, ∀ j ∈ s, Summable (pairAt p (A i) (A j)))
    (h : ∀ i ∈ s, (∑ j ∈ s, ‖momentumPair p 0 (A i) (A j)‖) ≤ K) :
    momentumNorm p 0 (∑ i ∈ s, f i • A i)^2 ≤ K * ∑ i ∈ s, ‖f i‖^2 :=
  schur_at p 0 s f A hsum h

end Hubbard.Line.Many
