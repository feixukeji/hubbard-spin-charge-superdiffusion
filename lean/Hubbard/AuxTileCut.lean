module

public import Hubbard.AuxPhysical
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Interval inverse and cuts with an omitted current

The sites are `Fin L`, and the bounds `l,r` of `[l,r)` are naturals so
that `r = L` is allowed. A bond `(x,x+1)` has label `x`. Restriction of
the retained labels to each subinterval is part of the definition of `bonds`.
-/

@[expose] public section
noncomputable section

namespace Hubbard.AuxTile
open AuxSplit AuxPhysical

section Convolution
variable {R : Type*} [Ring R]

/-- Ordered product at a single power of the formal variable. -/
def conv (f g : ℕ → R) (k : ℕ) := ∑ j ∈ Finset.range (k + 1), f j * g (k - j)

private lemma conv_assoc (f g h : ℕ → R) (k : ℕ) (hk : k ≤ 3) :
    conv (conv f g) h k = conv f (conv g h) k := by
  have hc : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl <;>
    simp [conv, Finset.sum_range_succ, add_mul, mul_add, mul_assoc] <;> abel

private lemma conv_sub_sum (f g : ℕ → R) (s : Finset ℕ) (a : ℕ → ℕ → R) (k : ℕ) :
    conv (fun j => f j - ∑ p ∈ s, a p j) g k =
      conv f g k - ∑ p ∈ s, conv (a p) g k := by
  simp only [conv, sub_mul, Finset.sum_mul, Finset.sum_sub_distrib]
  exact congrArg (_ - ·) Finset.sum_comm

end Convolution

def sites (L l r : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun x => l ≤ x.val ∧ x.val < r

def bonds (L : ℕ) (B : Finset ℕ) (l r : ℕ) : Finset (Fin L × Fin L) :=
  Finset.univ.filter fun e =>
    l ≤ e.1.val ∧ e.1.val + 1 = e.2.val ∧ e.2.val < r ∧ e.1.val ∈ B

variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] {L l r z : ℕ}
  (c : Fin L → Spin → A) (U : ℝ) (B : Finset ℕ)

def intervalT (l r : ℕ) := T (M c (sites L l r)) (Y c U (sites L l r) (bonds L B l r))

/-- First-tile recursion, with zero on the empty interval. Only coefficients
through order three will be used. -/
def W (l r : ℕ) : ℕ → Mat A :=
  if l < r then fun k =>
    intervalT c U B l r k - ∑ m ∈ Finset.Ioo l r,
      if _h : m < r then conv (W l m) (intervalT c U B m r) k else 0
  else 0
termination_by r

theorem W_empty (h : r ≤ l) (k : ℕ) : W c U B l r k = 0 := by
  rw [W, ite_eq_right (not_lt.mpr h)]
  rfl

theorem W_eq (h : l < r) (k : ℕ) :
    W c U B l r k = intervalT c U B l r k -
      ∑ m ∈ Finset.Ioo l r, conv (W c U B l m) (intervalT c U B m r) k := by
  rw [W, ite_eq_left h]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [(Finset.mem_Ioo.mp hm).2, dite_true]

variable {c B}

private lemma internal (l r : ℕ) (B : Finset ℕ) (e : Fin L × Fin L)
    (he : e ∈ bonds L B l r) : e.1 ∈ sites L l r ∧ e.2 ∈ sites L l r := by
  simp only [bonds, sites, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  omega

theorem intervalT_cut (hc : CAR c) (hl : l ≤ z) (hr : z + 1 < r) (hz : z ∉ B)
    (k : ℕ) (hk : k ≤ 3) :
    intervalT c U B l r k =
      conv (intervalT c U B l (z+1)) (intervalT c U B (z+1) r) k := by
  have hs : sites L l r = sites L l (z+1) ∪ sites L (z+1) r := by
    ext x
    simp [sites]
    omega
  have hb : bonds L B l r = bonds L B l (z+1) ∪ bonds L B (z+1) r := by
    ext e
    by_cases he : e.1.val ∈ B
    · have hn : e.1.val ≠ z := fun h => hz (h ▸ he)
      simp [bonds, he]
      omega
    · simp [bonds, he]
  have ho : ∀ x ∈ sites L l (z+1), ∀ y ∈ sites L (z+1) r, x < y := by
    intro x hx y hy
    simp only [sites, Finset.mem_filter] at hx hy
    omega
  unfold intervalT
  rw [hs, hb]
  exact AuxPhysical.T_split hc U ho (internal _ _ _) (internal _ _ _) k hk

private lemma split_cuts {R : Type*} [AddCommMonoid R] {m : ℕ} (hl : l < m) (hr : m < r)
    (f : ℕ → R) :
    ∑ p ∈ Finset.Ioo l r, f p =
      f m + ((∑ p ∈ Finset.Ioo l m, f p) + ∑ p ∈ Finset.Ioo m r, f p) := by
  have hu : Finset.Ioo l r = insert m (Finset.Ioo l m ∪ Finset.Ioo m r) := by
    ext p
    simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_union]
    omega
  have hd : Disjoint (Finset.Ioo l m) (Finset.Ioo m r) := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    exact (Finset.mem_Ioo.mp hp).2.not_gt (Finset.mem_Ioo.mp hq).1
  rw [hu, Finset.sum_insert (by simp), Finset.sum_union hd]

/-- An omitted internal bond kills every coefficient through degree three.
For a first tile ending before the cut we split the remaining `T`; a proper
first tile crossing the cut vanishes by induction. -/
theorem W_missing (hc : CAR c) (hl : l ≤ z) (hr : z + 1 < r) (hz : z ∉ B)
    (k : ℕ) (hk : k ≤ 3) : W c U B l r k = 0 := by
  induction r using Nat.strong_induction_on generalizing k with
  | ind r ih =>
    have hm : l < z+1 := by omega
    have right :
        (∑ p ∈ Finset.Ioo (z+1) r, conv (W c U B l p) (intervalT c U B p r) k) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_Ioo.mp hp
      unfold conv
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [ih p hp₂ hp₁ j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hk), zero_mul]
    let a := fun p => conv (W c U B l p) (intervalT c U B p (z+1))
    have left :
        (∑ p ∈ Finset.Ioo l (z+1), conv (W c U B l p) (intervalT c U B p r) k) =
        ∑ p ∈ Finset.Ioo l (z+1), conv (a p) (intervalT c U B (z+1) r) k := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hpz : p ≤ z := Nat.le_of_lt_succ (Finset.mem_Ioo.mp hp).2
      dsimp only [a]
      rw [conv_assoc _ _ _ k hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [intervalT_cut U hc hpz hr hz (k-j) (by omega)]
    have hw : W c U B l (z+1) =
        fun j => intervalT c U B l (z+1) j - ∑ p ∈ Finset.Ioo l (z+1), a p j :=
      funext (W_eq c U B hm)
    rw [W_eq c U B (hm.trans hr), sub_eq_zero, intervalT_cut U hc hl hr hz k hk,
      split_cuts hm hr, right, add_zero, left, hw, conv_sub_sum, sub_add_cancel]

end Hubbard.AuxTile
