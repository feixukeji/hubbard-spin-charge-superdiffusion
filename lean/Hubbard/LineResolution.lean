module

public import Hubbard.LineHalfProjection
public import Hubbard.LineCurrentClustering
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Strong resolution by half-line differences

The two ends of the filtration have trivial defects. The family of finite
partial sums consists of contractions, so the unconditional resolution for
all vectors follows from the exponentially convergent local case.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Line.GNS
open CARTrace

variable (p : Model) {a b m n : ℤ} {A : ChainAlg}

theorem F_ext {u v : Space p} (h : ∀ m, F p m u = F p m v) : u = v := by
  have he (m : ℤ) : P p m (u-v) = P p (m+1) (u-v) := by
    apply sub_eq_zero.mp
    rw [← F_apply, map_sub, h m, sub_self]
  have hconst (m : ℤ) : P p m (u-v) = P p 0 (u-v) := by
    induction m using Int.induction_on with
    | zero => rfl
    | succ i ih => exact (he _).symm.trans ih
    | pred i ih => rw [he, sub_add_cancel, ih]
  have hr := tendsto_nhds_unique (P_tendsto_zero p (u-v))
    (tendsto_const_nhds.congr (fun m => (hconst m).symm))
  have hl := tendsto_nhds_unique (P_tendsto_self p (u-v))
    (tendsto_const_nhds.congr (fun m => (hconst m).symm))
  exact sub_eq_zero.mp (hl.trans hr.symm)

theorem F_F_ne (h : m ≠ n) (u : Space p) : F p m (F p n u) = 0 := by
  apply ext_inner_right ℂ
  intro v
  rw [inner_zero_left, inner_F, F_orthogonal p h.symm]

theorem hasSum_F_of_summable {u : Space p} (hs : Summable (fun m => F p m u)) :
    HasSum (fun m => F p m u) u := by
  convert hs.hasSum using 1
  apply F_ext p
  intro n
  rw [(F p n).map_tsum hs, tsum_eq_single n, F_F]
  exact fun m hm => F_F_ne p (Ne.symm hm) u

theorem local_F_decay {r : ℕ}
    (ha : A ∈ alg annihilate (Set.Icc (-r:ℤ) r)) (m : ℤ) :
    ‖F p m (ket p A)‖ ≤ rate p ^ (m.natAbs-r) * (2 * ‖ket p A‖) := by
  have hr := rate_pos p
  by_cases h : m < -(r:ℤ)
  · rw [F_vanish p h (ket_mem_half p (alg_mono Set.Icc_subset_Ici_self ha)), norm_zero]
    positivity
  by_cases hm : (r:ℤ) ≤ m
  · rw [show m.natAbs - r = (m-r).toNat by omega]
    exact (norm_F_le_P p _ _).trans (norm_P_tail p hm (alg_mono Set.Icc_subset_Iic_self ha))
  rw [show m.natAbs - r = 0 by omega, pow_zero, one_mul, two_mul]
  exact (norm_F_le p _ _).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem local_F_exponential (ha : A ∈ alg annihilate (Set.Icc a b)) (m : ℤ) :
    ‖F p m (ket p A)‖ ≤ Real.exp (Real.log (rate p) * |(m:ℝ)|) *
      (Real.exp (-Real.log (rate p) * (a.natAbs + b.natAbs : ℝ)) * (2 * ‖ket p A‖)) := by
  let r := a.natAbs + b.natAbs
  have hA : A ∈ alg annihilate (Set.Icc (-r:ℤ) r) :=
    alg_mono (Set.Icc_subset_Icc (by unfold r; omega) (by unfold r; omega)) ha
  refine (local_F_decay p hA m).trans ?_
  rw [← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h₁ : |(m:ℝ)| - (a.natAbs + b.natAbs : ℝ) ≤ ((m.natAbs-r : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    unfold r
    exact_mod_cast (show m.natAbs ≤ (m.natAbs - (a.natAbs + b.natAbs)) +
      (a.natAbs + b.natAbs) by omega)
  calc
    _ = Real.exp (((m.natAbs-r:ℕ) : ℝ) * Real.log (rate p)) := by
      rw [Real.exp_nat_mul, Real.exp_log (rate_pos p)]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      refine (mul_le_mul_of_nonpos_right h₁ (Real.log_neg (rate_pos p) (rate_lt_one p)).le).trans_eq ?_
      ring

theorem summable_F_moments (ha : A ∈ alg annihilate (Set.Icc a b)) (d : ℕ) :
    Summable (fun m : ℤ => |(m:ℝ)| ^ d * ‖F p m (ket p A)‖) := by
  have hc := neg_pos.mpr (Real.log_neg (rate_pos p) (rate_lt_one p))
  have hs := (summable_pow_exp_int d hc).mul_right
    (Real.exp (-Real.log (rate p) * (a.natAbs + b.natAbs : ℝ)) * (2 * ‖ket p A‖))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_ hs
  intro m
  rw [neg_neg, mul_assoc]
  exact mul_le_mul_of_nonneg_left (local_F_exponential p ha m) (by positivity)

theorem summable_F_norm (ha : A ∈ alg annihilate (Set.Icc a b)) :
    Summable (fun m : ℤ => ‖F p m (ket p A)‖) := by
  simpa only [pow_zero, one_mul] using summable_F_moments p ha 0

theorem F_sum (s : Finset ℤ) (hm : m ∈ s) (u : Space p) :
    F p m (∑ n ∈ s, F p n u) = F p m u := by
  rw [map_sum, Finset.sum_eq_single_of_mem m hm, F_F]
  exact fun n _ hn => F_F_ne p (Ne.symm hn) u

theorem norm_sum_F (s : Finset ℤ) (u : Space p) : ‖∑ m ∈ s, F p m u‖ ≤ ‖u‖ := by
  let v := ∑ m ∈ s, F p m u
  have he : inner ℂ v v = inner ℂ u v := by
    change inner ℂ (∑ m ∈ s, F p m u) v = inner ℂ u (∑ m ∈ s, F p m u)
    rw [sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [inner_F, F_sum p s hm]
  by_cases h : v = 0
  · change ‖v‖ ≤ ‖u‖
    rw [h, norm_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  have ht := norm_inner_le_norm (𝕜 := ℂ) u v
  rw [← he, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq] at ht
  exact ht

/-- Unconditional resolution of the identity in the centred Gibbs space. -/
theorem hasSum_F (u : Space p) : HasSum (fun m => F p m u) u := by
  have hc : Equicontinuous (fun s : Finset ℤ => fun v : Space p => ∑ m ∈ s, F p m v) := by
    refine (LipschitzWith.uniformEquicontinuous _ 1 fun s =>
      LipschitzWith.of_dist_le_mul fun u v => ?_).equicontinuous
    simp only [dist_eq_norm, ← Finset.sum_sub_distrib, ← map_sub, NNReal.coe_one, one_mul]
    exact norm_sum_F p s _
  refine induction_local p (C := fun v => HasSum (fun m => F p m v) v) u
    (hc.isClosed_setOfPred_tendsto (l := atTop) continuous_id) fun a b A ha => ?_
  exact hasSum_F_of_summable p (summable_F_norm p ha).of_norm

@[simp] theorem tsum_F (u : Space p) : ∑' m, F p m u = u := (hasSum_F p u).tsum_eq

end Hubbard.Line.GNS
