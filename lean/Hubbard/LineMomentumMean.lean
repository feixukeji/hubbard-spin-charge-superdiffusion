module

public import Hubbard.LineMean
public import Hubbard.LinePhase

/-!
# Momentum-resolved spatial means on the infinite Hubbard chain

For arbitrary real momentum the finite Fourier sum of translates has
a positive centred square. Conjugation in the first slot produces the
character of the displacement. The modulus-one property preserves
absolute summability, so the normalized covariance converges.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped ComplexOrder

namespace Hubbard.Line

def momentumSum (k : ℝ) (n : ℕ) (a : ChainAlg) : ChainAlg :=
  ∑ i ∈ Finset.range n, phase k i • translate (i:ℤ) a

@[simp] theorem momentumSum_zero (n : ℕ) (a : ChainAlg) :
    momentumSum 0 n a = spatialSum n a := by
  simp only [momentumSum, spatialSum, phase_zero_left, one_smul]

theorem summable_phase_mul (k : ℝ) {f : ℤ → ℂ} (h : Summable f) :
    Summable (fun x : ℤ => phase k x * f x) := by
  refine Summable.of_norm_bounded h.norm fun x => ?_
  simp only [norm_mul, norm_phase, one_mul, le_refl]

variable (p : Model)

theorem chainCov_smul_smul (z w : ℂ) (a b : ChainAlg) :
    chainCov p (z • a) (w • b) = z * w * chainCov p a b := by
  simp only [chainCov, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
  ring

theorem chainCov_momentumSum (k : ℝ) (a b : ChainAlg) (n : ℕ) :
    chainCov p (star (momentumSum k n a)) (momentumSum k n b) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        phase k ((j:ℤ)-i) * chainCov p (star a) (translate ((j:ℤ)-i) b) := by
  rw [momentumSum, momentumSum, chainCov_finset_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [star_smul, ← map_star, chainCov_smul_smul, chainCov_translate_pair,
    sub_eq_add_neg, phase_add, phase_neg, mul_comm (phase k j)]

theorem chainCov_phase_mean_limit (k : ℝ) {a b : ChainAlg}
    (h : Summable (fun x : ℤ => chainCov p (star a) (translate x b))) :
    Tendsto (fun n => chainCov p (star (momentumSum k n a)) (momentumSum k n b) / (n : ℂ))
      atTop (𝓝 (∑' x : ℤ, phase k x * chainCov p (star a) (translate x b))) := by
  refine (spatialMean_limit (summable_phase_mul k h)).congr fun n => ?_
  rw [chainCov_momentumSum]

theorem chainCov_phase_sum_nonneg (k : ℝ) {a : ChainAlg}
    (h : Summable (fun x : ℤ => chainCov p (star a) (translate x a))) :
    0 ≤ ∑' x : ℤ, phase k x * chainCov p (star a) (translate x a) := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (chainCov_phase_mean_limit p k h)
    (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [div_eq_mul_inv]
  exact mul_nonneg (chainCov_square_nonneg p _) (by positivity)

end Hubbard.Line