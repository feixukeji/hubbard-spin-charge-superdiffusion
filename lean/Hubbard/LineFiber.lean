module

public import Hubbard.LineResolution

/-!
# The concrete momentum realization in the zeroth difference space

The first argument of the inner product is conjugate-linear. Translating
each difference back to the origin therefore gives the Fourier phase
with negative sign on the individual vectors.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Line.GNS
open CARTrace

variable (p : Model) (k : ℝ) {a b c d : ℤ} {A B : ChainAlg} {u v : Space p}

def piece (u : Space p) (m : ℤ) : Space p :=
  phase k (-m) • shift p (-m) (F p m u)

def fiber (u : Space p) : Space p := ∑' m, piece p k u m

@[simp] theorem norm_piece (u : Space p) (m : ℤ) :
    ‖piece p k u m‖ = ‖F p m u‖ := by
  rw [piece, norm_smul, norm_phase, one_mul, LinearIsometry.norm_map]

theorem summable_piece (hu : Summable (fun m => ‖F p m u‖)) :
    Summable (piece p k u) :=
  Summable.of_norm_bounded hu fun m => (norm_piece p k u m).le

theorem F_zero_piece (u : Space p) (m : ℤ) :
    F p 0 (piece p k u m) = piece p k u m := by
  have h := F_shift p m (-m) (F p m u)
  rw [add_neg_cancel, F_F] at h
  rw [piece, map_smul, h]

theorem F_zero_fiber (hu : Summable (fun m => ‖F p m u‖)) :
    F p 0 (fiber p k u) = fiber p k u := by
  rw [fiber, (F p 0).map_tsum (summable_piece p k hu)]
  exact tsum_congr (F_zero_piece p k u)

theorem inner_piece (u v : Space p) (m n : ℤ) :
    inner ℂ (piece p k u m) (piece p k v n) =
      phase k (m-n) * inner ℂ (F p m u) (shift p (m-n) v) := by
  have h := F_shift p n (m-n) v
  rw [show n + (m-n) = m by omega] at h
  rw [piece, piece, inner_smul_left, inner_smul_right, inner_shift, neg_neg,
    ← shift_add, ← sub_eq_add_neg, ← h, ← inner_F, F_F, ← mul_assoc]
  change star (phase k (-m)) * phase k (-n) * _ = _
  rw [phase_neg, star_star, sub_eq_add_neg, phase_add]

def joint (u v : Space p) (q : ℤ × ℤ) : ℂ :=
  inner ℂ (piece p k u q.1) (piece p k v q.2)

theorem summable_joint (hu : Summable (fun m => ‖F p m u‖))
    (hv : Summable (fun m => ‖F p m v‖)) : Summable (joint p k u v) := by
  have hs := hu.mul_of_nonneg hv (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  refine Summable.of_norm_bounded hs fun q => ?_
  apply (norm_inner_le_norm (𝕜 := ℂ) (piece p k u q.1) (piece p k v q.2)).trans
  rw [norm_piece, norm_piece]

theorem inner_fiber_joint (hu : Summable (fun m => ‖F p m u‖))
    (hv : Summable (fun m => ‖F p m v‖)) :
    inner ℂ (fiber p k u) (fiber p k v) = ∑' q, joint p k u v q := by
  rw [(summable_joint p k hu hv).tsum_prod]
  change innerSLFlip ℂ (fiber p k v) (∑' m, piece p k u m) = _
  rw [(innerSLFlip ℂ (fiber p k v)).map_tsum (summable_piece p k hu)]
  refine tsum_congr fun m => ?_
  exact (innerSL ℂ (piece p k u m)).map_tsum (summable_piece p k hv)

/-- Coordinates (displacement, left endpoint) to the original pair. -/
def displacement : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun q := (q.2, q.2 - q.1)
  invFun q := (q.1 - q.2, q.1)
  left_inv q := by ext <;> dsimp; omega
  right_inv q := by ext <;> dsimp; omega

theorem inner_fiber (hu : Summable (fun m => ‖F p m u‖))
    (hv : Summable (fun m => ‖F p m v‖)) :
    inner ℂ (fiber p k u) (fiber p k v) =
      ∑' z : ℤ, phase k z * inner ℂ u (shift p z v) := by
  have hs : Summable (fun q => joint p k u v (displacement q)) :=
    displacement.summable_iff.mpr (summable_joint p k hu hv)
  rw [inner_fiber_joint p k hu hv, ← displacement.tsum_eq, hs.tsum_prod]
  refine tsum_congr fun z => ?_
  have he := (innerSLFlip ℂ (shift p z v)).map_tsum (hasSum_F p u).summable
  rw [tsum_F] at he
  change inner ℂ u (shift p z v) = ∑' m, inner ℂ (F p m u) (shift p z v) at he
  rw [he, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  change inner ℂ (piece p k u m) (piece p k v (m-z)) = _
  rw [inner_piece, sub_sub_cancel]

/-- The identity is valid on arbitrary observables with summable differences,
including those for which membership in the analytic linear span is not given. -/
theorem inner_fiber_ket (hA : Summable (fun m => ‖F p m (ket p A)‖))
    (hB : Summable (fun m => ‖F p m (ket p B)‖)) :
    inner ℂ (fiber p k (ket p A)) (fiber p k (ket p B)) = momentumPair p k A B := by
  simp only [inner_fiber p k hA hB, shift_ket, inner_ket, momentumPair, pairAt]

theorem inner_fiber_local (ha : A ∈ alg annihilate (Set.Icc a b))
    (hb : B ∈ alg annihilate (Set.Icc c d)) :
    inner ℂ (fiber p k (ket p A)) (fiber p k (ket p B)) =
      inner ℂ (vector p k (alg_mem_span p ha)) (vector p k (alg_mem_span p hb)) := by
  rw [inner_vector]
  exact inner_fiber_ket p k (summable_F_norm p ha) (summable_F_norm p hb)

theorem norm_fiber_local (ha : A ∈ alg annihilate (Set.Icc a b)) :
    ‖fiber p k (ket p A)‖ = ‖vector p k (alg_mem_span p ha)‖ := by
  have h : ‖fiber p k (ket p A)‖ ^ 2 = ‖vector p k (alg_mem_span p ha)‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)
      (vector p k (alg_mem_span p ha)), inner_fiber_local p k ha ha]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

theorem norm_phase_sub_one (m : ℤ) : ‖phase k m - 1‖ ≤ 2 * (|k| * |(m:ℝ)|) := by
  have he : ‖Complex.I * (k : ℂ) * (m : ℂ)‖ = |k| * |(m:ℝ)| := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : |k| * |(m:ℝ)| ≤ 1
  · rw [← he]
    exact Complex.norm_exp_sub_one_le (he.le.trans h)
  apply (norm_sub_le _ _).trans
  rw [norm_phase, norm_one]
  linarith

theorem norm_phase_sub (l : ℝ) (m : ℤ) :
    ‖phase k m - phase l m‖ ≤ 2 * (|k-l| * |(m:ℝ)|) := by
  have he : (phase (k-l) m - 1) * phase l m = phase k m - phase l m := by
    rw [sub_mul, one_mul, phase, phase, phase, ← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  rw [← he, norm_mul, norm_phase, mul_one]
  exact norm_phase_sub_one _ m

theorem fiber_lipschitz (l : ℝ) (hu : Summable (fun m => ‖F p m u‖))
    (hw : Summable (fun m : ℤ => |(m:ℝ)| * ‖F p m u‖)) :
    ‖fiber p k u - fiber p l u‖ ≤
      2 * |k-l| * ∑' m : ℤ, |(m:ℝ)| * ‖F p m u‖ := by
  rw [fiber, fiber, ← (summable_piece p k hu).tsum_sub (summable_piece p l hu),
    ← tsum_mul_left]
  suffices hs : ∀ m : ℤ, ‖piece p k u m - piece p l u m‖ ≤
      2 * |k-l| * (|(m:ℝ)| * ‖F p m u‖) by
    have h := Summable.of_nonneg_of_le (fun m => norm_nonneg _) hs (hw.mul_left _)
    exact (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum hs (hw.mul_left _))
  intro m
  rw [piece, piece, ← sub_smul, norm_smul, LinearIsometry.norm_map]
  refine (mul_le_mul_of_nonneg_right (norm_phase_sub k l (-m)) (norm_nonneg _)).trans_eq ?_
  rw [Int.cast_neg, abs_neg]
  ring

theorem fiber_local_lipschitz (l : ℝ) (ha : A ∈ alg annihilate (Set.Icc a b)) :
    ‖fiber p k (ket p A) - fiber p l (ket p A)‖ ≤
      2 * |k-l| * ∑' m : ℤ, |(m:ℝ)| * ‖F p m (ket p A)‖ := by
  refine fiber_lipschitz p k l (summable_F_norm p ha) ?_
  simpa only [pow_one] using summable_F_moments p ha 1

end Hubbard.Line.GNS
