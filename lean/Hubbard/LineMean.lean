module

public import Hubbard.SpatialMean
public import Hubbard.LineLocalClustering

/-!
# Positivity of the spatially summed connected correlation

At finite length the square of a centred spatial sum is positive in the
infinite-chain Gibbs state. Translation invariance identifies its expected
value per site with a Cesàro mean of symmetric correlation sums.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped ComplexOrder

namespace Hubbard.Line

def spatialSum (n : ℕ) (a : ChainAlg) : ChainAlg :=
  ∑ i ∈ Finset.range n, translate (i:ℤ) a

variable (p : Model)

theorem chainCov_translate_pair (a b : ChainAlg) (i j : ℤ) :
    chainCov p (translate i a) (translate j b) = chainCov p a (translate (j-i) b) := by
  have he : translate i (a * translate (j-i) b) = translate i a * translate j b := by
    rw [map_mul, ← translate_add_apply, sub_add_cancel]
  rw [chainCov, chainCov, ← he, state_translate, state_translate, state_translate, state_translate]

theorem chainCov_finset_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ChainAlg) (b : κ → ChainAlg) :
    chainCov p (star (∑ i ∈ s, a i)) (∑ j ∈ t, b j) =
      ∑ i ∈ s, ∑ j ∈ t, chainCov p (star (a i)) (b j) := by
  rw [star_sum, chainCov, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rfl

theorem chainCov_spatialSum (a b : ChainAlg) (n : ℕ) :
    chainCov p (star (spatialSum n a)) (spatialSum n b) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        chainCov p (star a) (translate ((j:ℤ)-i) b) := by
  rw [spatialSum, spatialSum, chainCov_finset_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← map_star]
  exact chainCov_translate_pair p (star a) b i j

theorem chainCov_square_nonneg (a : ChainAlg) : 0 ≤ chainCov p (star a) a := by
  have hp := state_square p (a - state p a • (1 : ChainAlg))
  simp only [star_sub, star_smul, star_one, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, map_sub, map_smul, state_one, state_star, smul_eq_mul] at hp
  rw [chainCov, state_star]
  exact hp.trans_eq (by ring)

theorem chainCov_mean_limit {a b : ChainAlg}
    (h : Summable (fun x : ℤ => chainCov p (star a) (translate x b))) :
    Tendsto (fun n => chainCov p (star (spatialSum n a)) (spatialSum n b) / (n : ℂ))
      atTop (𝓝 (∑' x : ℤ, chainCov p (star a) (translate x b))) := by
  refine (spatialMean_limit (f := fun x : ℤ => chainCov p (star a) (translate x b)) h).congr
    fun n => ?_
  rw [chainCov_spatialSum]

theorem chainCov_sum_nonneg {a : ChainAlg}
    (h : Summable (fun x : ℤ => chainCov p (star a) (translate x a))) :
    0 ≤ ∑' x : ℤ, chainCov p (star a) (translate x a) := by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds (chainCov_mean_limit p h)
    (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [div_eq_mul_inv]
  exact mul_nonneg (chainCov_square_nonneg p _) (by positivity)

end Hubbard.Line