module

public import Hubbard.LineManyBlock

/-!
# Peeling either outer end of two separated words

When the two first centres are too far apart, the earlier block is
isolated and centred. When they are close, both can be cut from the tails
together. This avoids an expansion in all partitions of the two words.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many.Direction
open CARTrace

variable {p : Model} {w n : ℕ} {M P : ℝ} {x y : Block p w M}
    {U V : ChainAlg} {k : ℤ} {d : Bool}

def pos (d : Bool) (x : ℤ) := if d then x else -x
def front (d : Bool) (k : ℤ) := {i | pos d i ≤ k}
def rear (d : Bool) (k : ℤ) := {i | k < pos d i}

theorem pos_add (d : Bool) (x y : ℤ) : pos d (x+y) = pos d x + pos d y := by
  cases d <;> simp [pos,add_comm]

theorem rear_mono {a b : ℤ} (h : a ≤ b) : rear d b ⊆ rear d a :=
  fun _ hi => lt_of_le_of_lt h hi

theorem cluster (p : Model)
    (hu : U ∈ alg annihilate (front d k))
    (hv : V ∈ alg annihilate (rear d (k+n-1))) :
    ‖chainCov p U V‖ ≤ rate p ^ n * (2 * ‖U‖ * ‖V‖) := by
  cases d
  · refine chainCov_cluster p (k := -k-n) hu hv (Or.inr ⟨?_,?_⟩)
    all_goals
      intro i hi
      simp only [front,rear,pos,Set.mem_ofPred_eq,Set.mem_Ioi,Set.mem_Iic,
        Bool.false_eq_true,↓reduceIte] at hi ⊢
      omega
  · exact chainCov_cluster p (k := k) hu hv (Or.inl ⟨Set.Subset.rfl,Set.Subset.rfl⟩)


theorem left_mem (x : Block p w M) (hk : (pos d x.c) + w ≤ k) :
    x.op ∈ evenAlg annihilate (front d k) := by
  refine evenAlg_mono (fun a ha => ?_) x.local_even
  simp only [around,Set.mem_Icc,front,Set.mem_ofPred_eq] at ha ⊢
  cases d <;> simp only [pos, Bool.false_eq_true, ↓reduceIte] at hk ⊢ <;> omega

theorem right_mem (x : Block p w M) (hk : k < (pos d x.c) - w) :
    x.op ∈ alg annihilate (rear d k) := by
  refine alg_mono (fun a ha => ?_) (evenAlg_le x.local_even)
  simp only [around,Set.mem_Icc,rear,Set.mem_ofPred_eq] at ha ⊢
  cases d <;> simp only [pos, Bool.false_eq_true, ↓reduceIte] at hk ⊢ <;> omega

theorem split_commute (hn : 0 < n) (hu : U ∈ alg annihilate (rear d (k+n-1)))
    (hv : V ∈ evenAlg annihilate (front d k)) : Commute U V := by
  refine (even_comm car_line (Set.disjoint_left.mpr ?_) hv hu).symm
  intro i h₁ h₂
  simp only [front,rear,Set.mem_ofPred_eq] at h₁ h₂
  omega

theorem isolated_left (hn : 0 < n) (hx : (pos d x.c) + w ≤ k)
    (hu : U ∈ alg annihilate (rear d (k+n-1))) (hv : V ∈ alg annihilate (rear d (k+n-1))) :
    ‖state p (star (x.op * U) * V)‖ ≤ rate p ^ n * (2 * M * (‖U‖ * ‖V‖)) := by
  have hx' := left_mem x hx
  have hc := split_commute hn (star_mem hu) (star_mem hx')
  rw [star_mul,hc.eq,mul_assoc]
  have h := cluster p (k := k) (n := n) (star_mem (evenAlg_le hx'))
    (mul_mem (star_mem hu) hv)
  rw [chainCov,state_star,x.centred,star_zero,zero_mul,sub_zero,norm_star] at h
  have hM := (norm_nonneg _).trans x.bound
  have hp := rate_pos p
  refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left x.bound (by norm_num)) ?_ (norm_nonneg _) (by positivity))
      (by positivity))
  exact (norm_mul_le _ _).trans_eq (by rw [norm_star])

theorem isolated_bound (hn : 0 < n) (hx : (pos d x.c) + 2*w + n ≤ (pos d y.c))
    (hu : U ∈ alg annihilate (rear d ((pos d x.c) + 3*w + 2*n - 1)))
    (hv : V ∈ alg annihilate (rear d ((pos d y.c) + 3*w + 2*n - 1)))
    (hu' : ‖U‖ ≤ P) (hv' : ‖V‖ ≤ P) :
    ‖state p (star (x.op * U) * (y.op * V))‖ ≤ rate p ^ n * (2 * (M*M) * (P*P)) := by
  have hM := (norm_nonneg _).trans x.bound
  have hP := (norm_nonneg _).trans hu'
  have hp := rate_pos p
  refine (isolated_left (V := y.op * V) hn le_rfl
    (alg_mono (rear_mono (by omega)) hu)
    (mul_mem (right_mem y (by omega)) (alg_mono (rear_mono (by omega)) hv))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul hu' (norm_mul_le_of_le y.bound hv') (norm_nonneg _) hP)
    (show 0 ≤ 2*M by positivity)) (show 0 ≤ rate p ^ n by positivity)).trans_eq ?_
  ring

theorem matched_bound (hn : 0 < n) (hx : (pos d x.c) ≤ (pos d y.c) + 2*w + n) (hy : (pos d y.c) ≤ (pos d x.c) + 2*w + n)
    (hu : U ∈ alg annihilate (rear d ((pos d x.c) + 3*w + 2*n - 1)))
    (hv : V ∈ alg annihilate (rear d ((pos d y.c) + 3*w + 2*n - 1)))
    (hu' : ‖U‖ ≤ P) (hv' : ‖V‖ ≤ P) :
    ‖state p (star (x.op * U) * (y.op * V))‖ ≤
      ‖state p (star x.op * y.op)‖ * ‖state p (star U * V)‖ +
        rate p ^ n * (2 * (M*M) * (P*P)) := by
  let k := max (pos d x.c) (pos d y.c) + w
  have hU : U ∈ alg annihilate (rear d (k+n-1)) :=
    alg_mono (rear_mono (by unfold k; omega)) hu
  have hV : V ∈ alg annihilate (rear d (k+n-1)) :=
    alg_mono (rear_mono (by unfold k; omega)) hv
  have he := mul_mem (star_mem (left_mem x (show (pos d x.c)+w ≤ k by unfold k; omega)))
    (left_mem y (show (pos d y.c)+w ≤ k by unfold k; omega))
  have hc := split_commute hn (star_mem hU) he
  rw [star_mul, mul_assoc, ← mul_assoc (star x.op), ← mul_assoc (star U), hc.eq, mul_assoc]
  have h := cluster p (k := k) (n := n) (evenAlg_le he)
    (mul_mem (star_mem hU) hV)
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

theorem peel (hn : 0 < n)
    (hu : U ∈ alg annihilate (rear d ((pos d x.c) + 3*w + 2*n - 1)))
    (hv : V ∈ alg annihilate (rear d ((pos d y.c) + 3*w + 2*n - 1)))
    (hu' : ‖U‖ ≤ P) (hv' : ‖V‖ ≤ P) :
    ‖state p (star (x.op * U) * (y.op * V))‖ ≤
      ‖state p (star x.op * y.op)‖ * ‖state p (star U * V)‖ +
        rate p ^ n * (2 * (M*M) * (P*P)) := by
  rcases le_total ((pos d x.c) + 2*w + n) (pos d y.c) with h|h
  · exact (isolated_bound hn h hu hv hu' hv').trans (le_add_of_nonneg_left (by positivity))
  rcases le_total ((pos d y.c) + 2*w + n) (pos d x.c) with g|g
  · have he : ‖state p (star (x.op * U) * (y.op * V))‖ =
        ‖state p (star (y.op * V) * (x.op * U))‖ := by
      rw [← norm_star (state p _), ← state_star, star_mul, star_star]
    rw [he]
    exact (isolated_bound hn g hv hu hv' hu').trans (le_add_of_nonneg_left (by positivity))
  exact matched_bound hn g h hu hv hu' hv'

end Hubbard.Line.Many.Direction