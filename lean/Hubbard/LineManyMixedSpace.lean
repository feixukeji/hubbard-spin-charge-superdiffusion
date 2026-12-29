module

public import Hubbard.LineManyMixedRow

/-!
# Geometry of ordinary sites around one special group

The physical word puts the special observable first. Even locality allows
us to move it behind the ordinary sites, ordered from the two outer ends
towards the group. The internal coordinates can coincide or be far apart.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open CARTrace

variable {p : Model} {w m j g n : ℕ} {M : ℝ} {x : Fin j ⊕ Fin m → ℤ}

def fromLeft (g : ℕ) (i : Fin m) : Bool := decide (i.val < g)

structure Geometry (w n g : ℕ) (x : Fin j ⊕ Fin m → ℤ) : Prop where
  ordered : ∀ i k, i < k → x (.inr i) + 4 + 2*n ≤ x (.inr k)
  apart : ∀ i k, if i.val < g then x (.inr i) + 4 + w + 2*n ≤ x (.inl k)
    else x (.inl k) + 4 + w + 2*n ≤ x (.inr i)

theorem Geometry.later (hx : Geometry w n g x) (hg : g ≤ m)
    {i k : Fin m} (hik : i < k) :
    around (x (.inr (splitOrder g hg k))) 1 ⊆
      remaining n (fromLeft g i) (x (.inr (splitOrder g hg i))) := by
  intro z hz
  simp only [around,Set.mem_Icc] at hz
  by_cases hi : i.val < g
  · have := hx.ordered _ _ (splitOrder_inc g hg i k hik hi)
    simp only [remaining,Direction.rear,Set.mem_ofPred_eq,Direction.pos,fromLeft,decide_eq_true_eq,
      ite_eq_left hi]
    omega
  · have := hx.ordered _ _ (splitOrder_dec g hg i k hik (by omega))
    simp only [remaining,Direction.rear,Set.mem_ofPred_eq,Direction.pos,fromLeft,
      decide_eq_true_eq,ite_eq_right hi]
    omega

theorem Geometry.last (hx : Geometry w n g x) (hg : g ≤ m)
    (i : Fin m) (k : Fin j) :
    around (x (.inl k)) w ⊆
      remaining n (fromLeft g i) (x (.inr (splitOrder g hg i))) := by
  intro z hz
  simp only [around,Set.mem_Icc] at hz
  have h := hx.apart (splitOrder g hg i) k
  by_cases hi : i.val < g
  · rw [splitOrder_left g hg i hi,ite_eq_left hi] at h
    simp only [remaining,Direction.rear,Set.mem_ofPred_eq,Direction.pos,fromLeft,decide_eq_true_eq,
      splitOrder_left g hg i hi,ite_eq_left hi]
    omega
  · rw [ite_eq_right (not_lt.mpr (splitOrder_right g hg i (by omega)))] at h
    simp only [remaining,Direction.rear,Set.mem_ofPred_eq,Direction.pos,fromLeft,
      decide_eq_true_eq,ite_eq_right hi]
    omega

variable (S : Fin j → Block p w M) (a : Fin m → Axis) (q : Option (Fin m))

theorem mixed_outer (hf : p.h = 0) (hM : 1 ≤ M) (hj : j ≤ 3)
    (hS : ∀ i, (S i).c = 0) (hg : g ≤ m) (hx : Geometry w n g x) :
    Outer n (fromLeft g) (orderedSites p hf M a q (splitOrder g hg) x)
      (groupAt S (x ∘ Sum.inl)) := by
  refine ⟨?_,colon_centred _,?_,?_⟩
  · exact (norm_colon _).trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hM hj) (show (0:ℝ) ≤ 5 by norm_num)).trans (le_max_right ..))
  · intro i k hik
    exact alg_mono (hx.later hg hik) (evenAlg_le (site_mem p a q _ _))
  · intro i
    apply evenAlg_le
    apply colon_even
    intro k
    simp only [Block.shift,hS,zero_add,Function.comp_apply]
    exact hx.last hg i k

theorem commute_remaining {dir : Bool} (hn : 0 < n) (X : Block p 1 M)
    {A : ChainAlg} (ha : A ∈ alg annihilate (remaining n dir X.c)) :
    Commute X.op A := by
  refine (Direction.split_commute hn (alg_mono (Direction.rear_mono ?_) ha)
    (Direction.left_mem (d := dir) X le_rfl)).symm
  omega

theorem mixed_reorder (hf : p.h = 0) (hM : 1 ≤ M) (hj : j ≤ 3)
    (hS : ∀ i, (S i).c = 0) (hg : g ≤ m) (hn : 0 < n) (hx : Geometry w n g x) :
    groupAt S (x ∘ Sum.inl) * spinWord p a q (x ∘ Sum.inr) =
      word (orderedSites p hf M a q (splitOrder g hg) x) * groupAt S (x ∘ Sum.inl) := by
  let e := splitOrder g hg
  let X := orderedSites p hf M a q e x
  have h := mixed_outer S a q hf hM hj hS hg hx
  refine mul_prod_reorder _ (fun i => site p a q i (x (.inr i))) e ?_ ?_
  · intro i k hik
    obtain ⟨r,rfl⟩ := e.surjective i
    obtain ⟨s,rfl⟩ := e.surjective k
    have hrs : r ≠ s := fun he => hik (congrArg e he)
    rcases lt_or_gt_of_ne hrs with hr|hr
    · exact commute_remaining hn (X r) (h.later r s hr)
    · exact (commute_remaining hn (X s) (h.later s r hr)).symm
  · intro i
    obtain ⟨r,rfl⟩ := e.surjective i
    exact (commute_remaining hn (X r) (h.last r)).symm

theorem mixed_box {L : ℕ} (hf : p.h = 0) (hS : ∀ i, (S i).c = 0)
    (e : Equiv.Perm (Fin m)) (hx : ∀ i, (x i).natAbs + (w+1) ≤ L) :
    word (orderedSites p hf M a q e x) * groupAt S (x ∘ Sum.inl) ∈
      alg annihilate (box L : Set ℤ) := by
  refine mul_mem (word_box ?_) (evenAlg_le (colon_even _ ?_))
  · intro i
    exact (Nat.add_le_add_left (show 1 ≤ w+1 by omega) _).trans (hx (.inr (e i)))
  · intro i z hz
    have := hx (.inl i)
    simp only [Block.shift,hS,zero_add,Function.comp_apply,around,Set.mem_Icc] at hz
    rw [Finset.mem_coe,mem_box]
    omega

end Hubbard.Line.Many