module

public import Hubbard.TraceBrownian
public import Hubbard.RingGaussianLaw
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Dyadic increment estimates for the three coordinate processes

The fourth moment gives a summable bound after taking the union over
all edges of a dyadic mesh on a bounded interval. The second moment
will also identify the limiting process at each fixed time.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
namespace Hubbard.TraceBrownian
open Line.Gaussian

private theorem gaussian_even_moment {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) prob) (k : ℕ) :
    (∫ ω, X ω ^ (2*k) ∂prob) = (v : ℝ) ^ k * (pairing k : ℝ) := by
  have hscale : HasLaw (fun x : ℝ => Real.sqrt v * x)
      (gaussianReal 0 v) (gaussianReal 0 1) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have hm : Measurable (fun x : ℝ => x ^ (2*k)) := by fun_prop
  change (∫ ω, ((fun x : ℝ => x ^ (2*k)) ∘ X) ω ∂prob) = _
  rw [hX.integral_comp hm.aestronglyMeasurable, ← hscale.integral_comp hm.aestronglyMeasurable]
  simp only [Function.comp_apply, mul_pow, integral_const_mul]
  rw [pow_mul, Real.sq_sqrt v.coe_nonneg, ← standardMoment, standardMoment_even]

theorem B_dist_moment (a : Fin 3) (s t : ℝ≥0) (k : ℕ) :
    (∫ ω, dist (B a s ω) (B a t ω) ^ (2*k) ∂prob) =
      dist s t ^ k * (pairing k : ℝ) := by
  simp only [Real.dist_eq, pow_abs_two_mul]
  exact gaussian_even_moment ((isPreBrownianReal_B a).hasLaw_sub s t) k

theorem B_dist_markov (a : Fin 3) (s t : ℝ≥0) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ (2*k) * prob.real {ω | u ≤ dist (B a s ω) (B a t ω)} ≤
      dist s t ^ k * (pairing k : ℝ) := by
  have hm : MemLp (B a s - B a t) (↑(2*k) : ℝ≥0∞) prob :=
    ((isPreBrownianReal_B a).hasLaw_sub s t).memLp (memLp_id_gaussianReal' _ (by finiteness))
  have hi : Integrable (fun ω => dist (B a s ω) (B a t ω) ^ (2*k)) prob := by
    simpa only [dist_eq_norm, Pi.sub_apply] using hm.integrable_norm_pow'
  rw [← B_dist_moment]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (pow_nonneg hu _))
    (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => pow_nonneg dist_nonneg _) hi _)
  exact fun _ h => pow_le_pow_left₀ hu h _

namespace Dyadic

def node (m k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2^m

theorem node_dist (m k : ℕ) : dist (node m k) (node m (k+1)) = 1 / (2:ℝ)^m := by
  rw [NNReal.dist_eq, abs_sub_comm]
  unfold node
  push_cast
  rw [add_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]

/-- The edge threshold at level `m` is `ratio ^ m = 2 ^ (-m/8)`. -/
def ratio : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 8)

theorem ratio_pos : 0 < ratio := by unfold ratio; positivity

theorem ratio_lt_one : ratio < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

theorem ratio_pow (m : ℕ) : ratio ^ m = (2 : ℝ) ^ (-(m : ℝ) / 8) := by
  unfold ratio
  rw [← Real.rpow_mul_natCast (by norm_num)]
  ring_nf

theorem ratio_eighth (m : ℕ) : (ratio ^ m) ^ 8 = 1 / (2:ℝ)^m := by
  rw [pow_right_comm, ratio_pow]
  norm_num [Real.rpow_neg, one_div]
  rw [one_div, inv_pow]

private def large (a : Fin 3) (m k : ℕ) : Set Ω :=
  {ω | ratio ^ m ≤ dist (B a (node m k) ω) (B a (node m (k+1)) ω)}

private theorem large_le (a : Fin 3) (m k : ℕ) :
    prob.real (large a m k) ≤ 3 * (ratio ^ 4)^m / (2:ℝ)^m := by
  have h := B_dist_markov a (node m k) (node m (k+1)) 2 (pow_nonneg ratio_pos.le m)
  rw [node_dist] at h
  rw [show (pairing 2 : ℝ) = 3 by norm_num [pairing]] at h
  apply (mul_le_mul_iff_right₀ (pow_pos (pow_pos ratio_pos m) 4)).mp
  refine h.trans_eq ?_
  rw [pow_right_comm ratio 4 m, div_eq_mul_one_div (3 * _), ← ratio_eighth]
  ring

private def bad (a : Fin 3) (K m : ℕ) : Set Ω :=
  ⋃ k ∈ Finset.range (K * 2^m), large a m k

private theorem bad_le (a : Fin 3) (K m : ℕ) :
    prob.real (bad a K m) ≤ 3 * K * (ratio ^ 4)^m := by
  refine (measureReal_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum (fun k _ => large_le a m k)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  field_simp

theorem ae_edges (a : Fin 3) (K : ℕ) :
    ∀ᵐ ω ∂prob, ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, k < K * 2^m →
      dist (B a (node m k) ω) (B a (node m (k+1)) ω) ≤ ratio ^ m := by
  have hr := pow_nonneg ratio_pos.le 4
  have hs := (summable_geometric_of_lt_one hr
    (pow_lt_one₀ ratio_pos.le ratio_lt_one (by decide : 4 ≠ 0))).mul_left (3 * (K:ℝ))
  have h : (∑' m, prob (bad a K m)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (show ENNReal.ofReal (∑' m, 3 * (K:ℝ) * (ratio ^ 4)^m) ≠ ∞
      from ENNReal.ofReal_ne_top) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun m => mul_nonneg (by positivity) (pow_nonneg hr m)) hs]
    refine tsum_le_tsum fun m => ?_
    rw [← ofReal_measureReal (measure_ne_top prob _)]
    exact ENNReal.ofReal_le_ofReal (bad_le a K m)
  filter_upwards [ae_eventually_notMem h] with ω hω
  filter_upwards [hω] with m hm
  intro k hk
  exact le_of_not_ge fun he => hm (Set.mem_biUnion (Finset.mem_range.mpr hk) he)

end Dyadic
end Hubbard.TraceBrownian
