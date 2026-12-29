module

public import Hubbard.LineCenteredGNS
import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# Right half-line spaces and their orthogonal differences

The projections are formed in the centred infinite Gibbs representation.
All sites in the half-line algebra are allowed, including odd CAR generators.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Line.GNS
open CARTrace

variable (p : Model) {m n : ℤ} {A : ChainAlg} {u v : Space p}

def half (m : ℤ) : Submodule ℂ (Space p) :=
  (Submodule.map (ket p) (alg annihilate (Set.Ici m)).toSubalgebra.toSubmodule).topologicalClosure

theorem closed_half (m : ℤ) : IsClosed (half p m : Set (Space p)) :=
  Submodule.isClosed_topologicalClosure _

instance complete_half (m : ℤ) : CompleteSpace ↥(half p m) :=
  (closed_half p m).isComplete.completeSpace_coe

theorem half_anti : Antitone (half p) := by
  intro m n h
  exact Submodule.topologicalClosure_mono (Submodule.map_mono fun _ ha =>
    alg_mono (Set.Ici_subset_Ici.mpr h) ha)

theorem ket_mem_half (h : A ∈ alg annihilate (Set.Ici m)) : ket p A ∈ half p m :=
  Submodule.le_topologicalClosure _ ⟨A, h, rfl⟩

theorem half_induction {C : Space p → Prop} (hu : u ∈ half p m)
    (hc : IsClosed {v | C v})
    (h : ∀ A ∈ alg annihilate (Set.Ici m), C (ket p A)) : C u := by
  refine closure_minimal (s := ((Submodule.map (ket p)
    (alg annihilate (Set.Ici m)).toSubalgebra.toSubmodule) : Set (Space p))) ?_ hc hu
  rintro _ ⟨A, ha, rfl⟩
  exact h A ha

theorem shift_mem_half (i : ℤ) (hu : u ∈ half p m) : shift p i u ∈ half p (m+i) := by
  refine half_induction p (C := fun v => shift p i v ∈ half p (m+i)) hu
    ((closed_half p _).preimage (shift p i).continuous) fun A ha => ?_
  rw [shift_ket]
  exact ket_mem_half p (translate_mem_alg i ha fun j hj => by
    rw [Set.mem_Ici] at hj ⊢
    omega)

def P (m : ℤ) : Space p →L[ℂ] Space p := (half p m).starProjection

def F (m : ℤ) : Space p →L[ℂ] Space p := P p m - P p (m+1)

theorem F_apply (m : ℤ) (u : Space p) : F p m u = P p m u - P p (m+1) u := rfl

theorem P_mem (m : ℤ) (u : Space p) : P p m u ∈ half p m :=
  (half p m).starProjection_apply_mem u

theorem P_of_mem (hu : u ∈ half p m) : P p m u = u :=
  Submodule.starProjection_eq_self_iff.mpr hu

theorem inner_P (m : ℤ) (u v : Space p) :
    inner ℂ (P p m u) v = inner ℂ u (P p m v) :=
  (half p m).inner_starProjection_left_eq_right u v

theorem norm_P_le (m : ℤ) (u : Space p) : ‖P p m u‖ ≤ ‖u‖ :=
  (half p m).norm_starProjection_apply_le u

theorem P_P_le (h : m ≤ n) (u : Space p) : P p m (P p n u) = P p n u :=
  P_of_mem p (half_anti p h (P_mem p _ _))

theorem P_P_ge (h : n ≤ m) (u : Space p) : P p m (P p n u) = P p m u := by
  apply ext_inner_right ℂ
  intro v
  rw [inner_P, inner_P, P_P_le p h, inner_P]

theorem P_shift (m i : ℤ) (u : Space p) :
    P p (m+i) (shift p i u) = shift p i (P p m u) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (shift_mem_half p i (P_mem p m u)) fun v hv => ?_
  rw [← map_sub, inner_shift]
  have h := shift_mem_half p (-i) hv
  rw [add_neg_cancel_right] at h
  exact Submodule.starProjection_inner_eq_zero _ _ h

theorem F_shift (m i : ℤ) (u : Space p) :
    F p (m+i) (shift p i u) = shift p i (F p m u) := by
  rw [F_apply, F_apply, P_shift, add_right_comm m i 1, P_shift, map_sub]

theorem F_mem (m : ℤ) (u : Space p) : F p m u ∈ half p m :=
  (half p m).sub_mem (P_mem p _ _) (half_anti p (by omega : m ≤ m+1) (P_mem p _ _))

theorem F_vanish (h : m < n) (hu : u ∈ half p n) : F p m u = 0 := by
  rw [F_apply, P_of_mem p (half_anti p h.le hu),
    P_of_mem p (half_anti p (by omega : m+1 ≤ n) hu), sub_self]

theorem inner_F (m : ℤ) (u v : Space p) :
    inner ℂ (F p m u) v = inner ℂ u (F p m v) := by
  rw [F_apply, F_apply, inner_sub_left, inner_sub_right, inner_P, inner_P]

@[simp] theorem F_F (m : ℤ) (u : Space p) : F p m (F p m u) = F p m u := by
  rw [F_apply, P_of_mem p (F_mem p _ _), F_apply, map_sub,
    P_P_ge p (by omega : m ≤ m+1), P_P_le p le_rfl, sub_self, sub_zero]

theorem F_orthogonal (h : m ≠ n) (u v : Space p) :
    inner ℂ (F p m u) (F p n v) = 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [inner_F, F_vanish p h (F_mem p n v), inner_zero_right]
  · rw [← inner_F p n, F_vanish p h (F_mem p m u), inner_zero_left]

theorem norm_F_le (m : ℤ) (u : Space p) : ‖F p m u‖ ≤ ‖u‖ := by
  by_cases h : F p m u = 0
  · rw [h, norm_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h)
  have ht := norm_inner_le_norm (𝕜 := ℂ) u (F p m u)
  rw [← F_F p m u, ← inner_F p m, F_F, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), sq] at ht
  exact ht

theorem F_P (m : ℤ) (u : Space p) : F p m (P p m u) = F p m u := by
  rw [F_apply, P_P_le p le_rfl, P_P_ge p (by omega : m ≤ m+1), F_apply]

theorem norm_F_le_P (m : ℤ) (u : Space p) : ‖F p m u‖ ≤ ‖P p m u‖ :=
  by simpa only [F_P] using norm_F_le p m (P p m u)

theorem inner_half_bound {b : ℤ} (h : b ≤ m)
    (ha : A ∈ alg annihilate (Set.Iic b)) (hv : v ∈ half p m) :
    ‖inner ℂ (ket p A) v‖ ≤ rate p ^ (m-b).toNat * (2 * ‖ket p A‖ * ‖v‖) := by
  refine half_induction p (C := fun w => ‖inner ℂ (ket p A) w‖ ≤
    rate p ^ (m-b).toNat * (2 * ‖ket p A‖ * ‖w‖)) hv
    (isClosed_le (continuous_const.inner (𝕜 := ℂ) continuous_id).norm
      (continuous_const.mul (continuous_const.mul continuous_id.norm))) fun B hb => ?_
  rw [← ket_centred p A, ← ket_centred p B, inner_ket, ket_centred, ket_centred,
    norm_ket_centred, norm_ket_centred]
  have hA : LR.centred p A ∈ alg annihilate (Set.Iic b) :=
    sub_mem ha ((alg annihilate _).smul_mem (one_mem _) _)
  have hB : LR.centred p B ∈ alg annihilate (Set.Ici m) :=
    sub_mem hb ((alg annihilate _).smul_mem (one_mem _) _)
  refine chainCov_cluster_inner p (k := b) hA hB (Or.inl ⟨Set.Subset.rfl, ?_⟩)
  intro i hi
  rw [Set.mem_Ici] at hi
  rw [Set.mem_Ioi]
  omega

theorem norm_P_tail {b : ℤ} (h : b ≤ m) (ha : A ∈ alg annihilate (Set.Iic b)) :
    ‖P p m (ket p A)‖ ≤ rate p ^ (m-b).toNat * (2 * ‖ket p A‖) := by
  have h₀ := rate_pos p
  by_cases hz : P p m (ket p A) = 0
  · rw [hz, norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
  have ht := inner_half_bound p h ha (P_mem p m (ket p A))
  rw [← P_P_le p (show m ≤ m from le_rfl) (ket p A), ← inner_P, P_P_le p le_rfl,
    inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq, ← mul_assoc] at ht
  exact ht

theorem P_equicontinuous : Equicontinuous (fun m u => P p m u) := by
  refine (LipschitzWith.uniformEquicontinuous _ 1 fun m =>
    LipschitzWith.of_dist_le_mul fun u v => ?_).equicontinuous
  simp only [dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  exact norm_P_le p m _

theorem P_tendsto_zero (u : Space p) :
    Tendsto (fun m => P p m u) atTop (𝓝 0) := by
  refine induction_local p (C := fun v => Tendsto (fun m => P p m v) atTop (𝓝 0)) u
    ((P_equicontinuous p).isClosed_setOfPred_tendsto continuous_const) fun a b A ha => ?_
  have h : Tendsto (fun m : ℤ => (m-b).toNat) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (b + (n:ℤ))] with m hm
    omega
  have ht := ((rate_tendsto p).comp h).mul_const (2 * ‖ket p A‖)
  rw [zero_mul] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop b] with m hm
  exact norm_P_tail p hm (alg_mono Set.Icc_subset_Iic_self ha)

theorem P_tendsto_self (u : Space p) :
    Tendsto (fun m => P p m u) atBot (𝓝 u) := by
  refine induction_local p (C := fun v => Tendsto (fun m => P p m v) atBot (𝓝 v)) u
    ((P_equicontinuous p).isClosed_setOfPred_tendsto continuous_id) fun a b A ha => ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot a] with m hm
  exact (P_of_mem p (half_anti p hm (ket_mem_half p (alg_mono Set.Icc_subset_Ici_self ha)))).symm

end Hubbard.Line.GNS
