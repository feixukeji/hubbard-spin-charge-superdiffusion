module

public import Hubbard.LineMomentum
public import Hubbard.LineLiebRobinson

/-!
# Lieb–Robinson tails in every momentum seminorm

For an observable approximable on a growing interval the displacement
correlations have a plateau of the original width and two geometric tails.
This keeps the cost of the interval length polynomial. The bound applies
in particular to the error of the real-time internal evolution.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.LR
open CARTrace

variable (p : Model) {a b : ℤ} {A : ChainAlg} {C : ℝ}

/-- One decay factor shared by the two truncations and the intervening gap. -/
def ratio : ℝ := Real.exp (max (-1) (Real.log (rate p)) / 3)

theorem ratio_pos : 0 < ratio p := Real.exp_pos _

theorem ratio_lt_one : ratio p < 1 := by
  rw [ratio, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos
    (max_lt (by norm_num) (Real.log_neg (rate_pos p) (rate_lt_one p))) (by norm_num)

theorem rate_le_ratio (s : ℕ) : rate p ^ s ≤ ratio p ^ (3*s) := by
  rw [pow_mul]
  apply pow_le_pow_left₀ (rate_pos p).le
  rw [ratio, ← Real.exp_nat_mul, ← Real.log_le_log_iff (rate_pos p) (Real.exp_pos _),
    Real.log_exp, Nat.cast_ofNat]
  linarith [le_max_right (-1 : ℝ) (Real.log (rate p))]

theorem exp_le_ratio (s : ℕ) : Real.exp (-(s:ℝ)) ≤ ratio p ^ (3*s) := by
  rw [← mul_neg_one (s:ℝ), Real.exp_nat_mul, pow_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [ratio, ← Real.exp_nat_mul, Real.exp_le_exp, Nat.cast_ofNat]
  linarith [le_max_left (-1 : ℝ) (Real.log (rate p))]

/-- A relative bound that can also be used for products of truncated orbits. -/
structure Approx (a b : ℤ) (C : ℝ) (A : ChainAlg) : Prop where
  bound : ‖A‖ ≤ C
  approx : ∀ r : ℕ, ∃ U ∈ alg annihilate (Set.Icc (a-r) (b+r)),
    ‖A-U‖ ≤ C * Real.exp (-(r:ℝ))

theorem Approx.cluster (h : Approx a b C A) (x : ℤ) :
    ‖pairAt p A A x‖ ≤ ratio p ^ (x.natAbs - ((b-a).natAbs+2)) * (14*C^2) := by
  let s := (x.natAbs - (b-a).natAbs) / 3
  have hC := (norm_nonneg _).trans h.bound
  obtain ⟨U, hu, hd⟩ := h.approx s
  have hq := ratio_pos p
  have he := hd.trans (mul_le_mul_of_nonneg_left (exp_le_ratio p s) hC)
  have hn : ‖U‖ ≤ 2*C := by
    have hu' := norm_le_norm_sub_add U A
    rw [norm_sub_rev] at hu'
    linarith [h.bound, mul_le_of_le_one_right hC (pow_le_one₀ hq.le
      (ratio_lt_one p).le (n := 3*s))]
  have hg : s ≤ x.natAbs - ((b+s)-(a-s)).natAbs := by unfold s; omega
  have hs : ‖pairAt p U U x‖ ≤ ratio p ^ (3*s) * (2 * (2*C) * (2*C)) := by
    refine (chainCov_Icc_inner p hu hu x).trans ?_
    have hp := (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le hg).trans
      (rate_le_ratio p s)
    have hn' := (stateNorm_le p U).trans hn
    exact mul_le_mul hp (mul_le_mul (mul_le_mul_of_nonneg_left hn' (by norm_num))
      hn' (stateNorm_nonneg p U) (by positivity))
      (mul_nonneg (mul_nonneg (by norm_num) (stateNorm_nonneg p U)) (stateNorm_nonneg p U))
      (by positivity)
  have hl : ‖pairAt p (A-U) A x‖ ≤ 2 * (C * ratio p ^ (3*s)) * C := by
    refine (norm_chainCov_le ..).trans ?_
    rw [norm_star, norm_translate]
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num)) h.bound
      (norm_nonneg _) (by positivity)
  have hr : ‖pairAt p U (A-U) x‖ ≤ 2 * (2*C) * (C * ratio p ^ (3*s)) := by
    refine (norm_chainCov_le ..).trans ?_
    rw [norm_star, norm_translate]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) he
      (norm_nonneg _) (by positivity)
  have heq : pairAt p A A x =
      pairAt p (A-U) A x + (pairAt p U (A-U) x + pairAt p U U x) := by
    rw [← pairAt_add_right, sub_add_cancel, ← pairAt_add_left, sub_add_cancel]
  rw [heq]
  refine (norm_add_le_of_le hl (norm_add_le_of_le hr hs)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hq.le
    (ratio_lt_one p).le (show x.natAbs-((b-a).natAbs+2) ≤ 3*s by unfold s; omega))
    (by positivity))
  exact le_of_eq (by ring)

theorem hasSum_ratio (d : ℕ) :
    HasSum (fun x : ℤ => ratio p ^ (x.natAbs - d))
      (((1 - ratio p)⁻¹ + d) + ((1 - ratio p)⁻¹ + d) - 1) := by
  have hgeom := hasSum_geometric_of_lt_one (ratio_pos p).le (ratio_lt_one p)
  have hs : HasSum (fun n : ℕ => ratio p ^ (n-d)) ((1 - ratio p)⁻¹ + d) := by
    have hc : ∑ i ∈ Finset.range d, ratio p ^ (i-d) = d := by
      calc
        _ = ∑ _i ∈ Finset.range d, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Nat.sub_eq_zero_of_le (Finset.mem_range.mp hi).le, pow_zero]
        _ = d := by simp
    rw [← hc, ← hasSum_nat_add_iff d]
    simpa only [Nat.add_sub_cancel] using hgeom
  have h1 : HasSum (fun n : ℕ => ratio p ^ ((n:ℤ).natAbs - d)) ((1-ratio p)⁻¹+d) := by
    simpa using hs
  have h2 : HasSum (fun n : ℕ => ratio p ^ ((-(n:ℤ)).natAbs - d)) ((1-ratio p)⁻¹+d) := by
    simpa using hs
  simpa only [Int.natAbs_zero, Nat.zero_sub, pow_zero] using
    HasSum.of_nat_of_neg (f := fun x : ℤ => ratio p ^ (x.natAbs - d)) h1 h2

/-- Explicit prefactor, growing only as the square root of the diameter. -/
def cost (d : ℕ) : ℝ := Real.sqrt (28 * ((1-ratio p)⁻¹ + d + 2))

theorem Approx.norm_vector_le (k : ℝ) (h : Approx a b C A) (hm : A ∈ lineSpan p) :
    ‖vector p k hm‖ ≤ cost p (b-a).natAbs * C := by
  have hs := (hasSum_ratio p ((b-a).natAbs+2)).mul_right (14*C^2)
  have ht := (summable_pairAt p hm hm).norm
  have hb := (norm_tsum_le_tsum_norm (summable_phase_mul k (summable_pairAt p hm hm)).norm)
  simp only [norm_mul, norm_phase, one_mul] at hb
  have hu : ‖vector p k hm‖ ^ 2 ≤ _ :=
    (norm_sq_vector p k hm).le.trans ((Complex.re_le_norm _).trans
      (hb.trans (ht.tsum_le_tsum (h.cluster p) hs.summable)))
  rw [hs.tsum_eq, Nat.cast_add, Nat.cast_ofNat] at hu
  have hC := (norm_nonneg _).trans h.bound
  have hp := sub_pos.mpr (ratio_lt_one p)
  unfold cost
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith [sq_nonneg C]

theorem expanded_mem {r : ℕ} (ha : A ∈ alg annihilate (Set.Icc a b)) :
    A ∈ alg annihilate (Set.Icc (a-r) (b+r)) :=
  alg_mono (Set.Icc_subset_Icc (by omega) (by omega)) ha

theorem approx_error (hab : a ≤ b) (ha : A ∈ alg annihilate (Set.Icc a b))
    (r : ℕ) (t : ℝ) :
    Approx (a-r) (b+r) (‖A‖ * Real.exp (8 * Real.exp 1 * |t| - (r+1 : ℝ)))
      (flow p t A - internal p (a-r) (b+r) t A) := by
  refine ⟨lieb_robinson p hab ha r t, fun s => ?_⟩
  have he := lieb_robinson p hab ha (r+s) t
  have hm := internal_mem p (expanded_mem (r := r+s) ha) t
  rw [Nat.cast_add, ← sub_sub, ← add_assoc] at hm
  refine ⟨_, sub_mem hm (expanded_mem (r := s) (internal_mem p (expanded_mem ha) t)), ?_⟩
  rw [sub_sub_sub_cancel_right, mul_assoc, ← Real.exp_add]
  rw [Nat.cast_add, ← sub_sub, ← add_assoc, Nat.cast_add] at he
  convert he using 3
  ring

theorem vector_sub {A B : ChainAlg} (k : ℝ) (ha : A ∈ lineSpan p) (hb : B ∈ lineSpan p) :
    vector p k ((lineSpan p).sub_mem ha hb) = vector p k ha - vector p k hb := by
  rw [eq_sub_iff_add_eq, ← vector_add]
  exact vector_congr _ _ _ _ (sub_add_cancel _ _)

/-- Uniform in every real momentum and time, including negative times. -/
theorem mode_lieb_robinson (k : ℝ) (hab : a ≤ b) (ha : A ∈ alg annihilate (Set.Icc a b))
    (r : ℕ) (t : ℝ) :
    ‖modeFlow p k t (vector p k (alg_mem_span p ha)) -
      vector p k (alg_mem_span p (internal_mem p (expanded_mem (r := r) ha) t))‖ ≤
      cost p ((b+r)-(a-r)).natAbs * (‖A‖ * Real.exp (8 * Real.exp 1 * |t| - (r+1 : ℝ))) := by
  rw [modeFlow_vector, ← vector_sub]
  exact (approx_error p hab ha r t).norm_vector_le p k _

end Hubbard.Line.LR
