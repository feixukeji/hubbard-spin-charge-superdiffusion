module

public import Hubbard.LineManyBlock

/-!
# Peeling the leftmost blocks of two separated words

When the two first centres are too far apart, the earlier block is
isolated and centred. When they are close, both can be cut from the tails
together. This avoids an expansion in all partitions of the two words.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open CARTrace

variable {p : Model} {w n : ℕ} {M P : ℝ} {x y : Block p w M}
    {U V : ChainAlg} {k : ℤ}

theorem Block.left_mem (x : Block p w M) (hk : x.c + w ≤ k) :
    x.op ∈ evenAlg annihilate (Set.Iic k) := by
  refine evenAlg_mono (fun a ha => ?_) x.local_even
  simp only [around,Set.mem_Icc,Set.mem_Iic] at ha ⊢
  omega

theorem Block.right_mem (x : Block p w M) (hk : k < x.c - w) :
    x.op ∈ alg annihilate (Set.Ioi k) := by
  refine alg_mono (fun a ha => ?_) (evenAlg_le x.local_even)
  simp only [around,Set.mem_Icc,Set.mem_Ioi] at ha ⊢
  omega

theorem split_commute (hn : 0 < n) (hu : U ∈ alg annihilate (Set.Ioi (k+n-1)))
    (hv : V ∈ evenAlg annihilate (Set.Iic k)) : Commute U V := by
  refine (even_comm car_line (Set.disjoint_left.mpr ?_) hv hu).symm
  intro i h₁ h₂
  simp only [Set.mem_Iic, Set.mem_Ioi] at h₁ h₂
  omega

theorem isolated_left (hn : 0 < n) (hx : x.c + w ≤ k)
    (hu : U ∈ alg annihilate (Set.Ioi (k+n-1))) (hv : V ∈ alg annihilate (Set.Ioi (k+n-1))) :
    ‖state p (star (x.op * U) * V)‖ ≤ rate p ^ n * (2 * M * (‖U‖ * ‖V‖)) := by
  have hx' := x.left_mem hx
  have hc := split_commute hn (star_mem hu) (star_mem hx')
  rw [star_mul,hc.eq,mul_assoc]
  have h := chainCov_cluster p (k := k) (N := n) (star_mem (evenAlg_le hx'))
    (mul_mem (star_mem hu) hv) (Or.inl ⟨Set.Subset.rfl, Set.Subset.rfl⟩)
  rw [chainCov,state_star,x.centred,star_zero,zero_mul,sub_zero,norm_star] at h
  have hM := (norm_nonneg _).trans x.bound
  have hp := rate_pos p
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left x.bound (by norm_num)) ?_ (norm_nonneg _) (by positivity))
      (by positivity))
  exact (norm_mul_le _ _).trans_eq (by rw [norm_star])

theorem isolated_bound (hn : 0 < n) (hx : x.c + 2*w + n ≤ y.c)
    (hu : U ∈ alg annihilate (Set.Ioi (x.c + 3*w + 2*n - 1)))
    (hv : V ∈ alg annihilate (Set.Ioi (y.c + 3*w + 2*n - 1)))
    (hu' : ‖U‖ ≤ P) (hv' : ‖V‖ ≤ P) :
    ‖state p (star (x.op * U) * (y.op * V))‖ ≤ rate p ^ n * (2 * (M*M) * (P*P)) := by
  have hM := (norm_nonneg _).trans x.bound
  have hP := (norm_nonneg _).trans hu'
  have hp := rate_pos p
  refine (isolated_left (V := y.op * V) hn le_rfl
    (alg_mono (Set.Ioi_subset_Ioi (by omega)) hu)
    (mul_mem (y.right_mem (by omega)) (alg_mono (Set.Ioi_subset_Ioi (by omega)) hv))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul hu' (norm_mul_le_of_le y.bound hv') (norm_nonneg _) hP)
    (show 0 ≤ 2*M by positivity)) (show 0 ≤ rate p ^ n by positivity)).trans_eq ?_
  ring

theorem matched_bound (hn : 0 < n) (hx : x.c ≤ y.c + 2*w + n) (hy : y.c ≤ x.c + 2*w + n)
    (hu : U ∈ alg annihilate (Set.Ioi (x.c + 3*w + 2*n - 1)))
    (hv : V ∈ alg annihilate (Set.Ioi (y.c + 3*w + 2*n - 1)))
    (hu' : ‖U‖ ≤ P) (hv' : ‖V‖ ≤ P) :
    ‖state p (star (x.op * U) * (y.op * V))‖ ≤
      ‖state p (star x.op * y.op)‖ * ‖state p (star U * V)‖ +
        rate p ^ n * (2 * (M*M) * (P*P)) := by
  let k := max x.c y.c + w
  have hU : U ∈ alg annihilate (Set.Ioi (k+n-1)) :=
    alg_mono (Set.Ioi_subset_Ioi (by unfold k; omega)) hu
  have hV : V ∈ alg annihilate (Set.Ioi (k+n-1)) :=
    alg_mono (Set.Ioi_subset_Ioi (by unfold k; omega)) hv
  have he := mul_mem (star_mem (x.left_mem (show x.c+w ≤ k by unfold k; omega)))
    (y.left_mem (show y.c+w ≤ k by unfold k; omega))
  have hc := split_commute hn (star_mem hU) he
  rw [star_mul, mul_assoc, ← mul_assoc (star x.op), ← mul_assoc (star U), hc.eq, mul_assoc]
  have h := chainCov_cluster p (k := k) (N := n) (evenAlg_le he)
    (mul_mem (star_mem hU) hV) (Or.inl ⟨Set.Subset.rfl, Set.Subset.rfl⟩)
  rw [chainCov] at h
  rw [add_comm, ← norm_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (h.trans ?_) le_rfl)
  have hp := rate_pos p
  have hM := (norm_nonneg _).trans x.bound
  refine mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (norm_mul_le_of_le ?_ y.bound) (by norm_num))
    (norm_mul_le_of_le ?_ hv') (norm_nonneg _) (by positivity)) (by positivity)
  · rw [norm_star]; exact x.bound
  · rw [norm_star]; exact hu'

end Hubbard.Line.Many