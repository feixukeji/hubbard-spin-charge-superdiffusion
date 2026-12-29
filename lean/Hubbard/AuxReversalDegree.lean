module

public import Hubbard.AuxReversalAction

/-!
# Time parity of the marked insertion

The time sign of a coefficient is determined by its power and by the
number of derivatives. Interval products add both indices. The two
endpoint sequences carry the same extra sign as the internal derivative.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxReversal
open Fock AuxSplit AuxPhysical AuxHermitian AuxTile AuxRebuild AuxEnds AuxEndpoint AuxConvolution

variable {L : ℕ}

def Graded (s : ℕ) (f : ℕ → Block L) : Prop :=
  ∀ k, theta (f k) = (-1 : ℂ)^(k+s) • f k

namespace Graded
variable {s t : ℕ} {f g : ℕ → Block L}

theorem add (hf : Graded s f) (hg : Graded s g) : Graded s (fun k => f k + g k) := by
  intro k
  rw [map_add, hf k, hg k, smul_add]

theorem sub (hf : Graded s f) (hg : Graded s g) : Graded s (fun k => f k - g k) := by
  intro k
  rw [map_sub, hf k, hg k, smul_sub]

theorem sum {I : Finset ℕ} {F : ℕ → ℕ → Block L} (h : ∀ i ∈ I, Graded s (F i)) :
    Graded s (fun k => ∑ i ∈ I, F i k) := by
  intro k
  rw [map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi k

theorem conv (hf : Graded s f) (hg : Graded t g) : Graded (s+t) (AuxTile.conv f g) := by
  intro k
  rw [AuxTile.conv, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  rw [map_mul, hf i, hg (k-i), smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add,
    show i+s+(k-i+t) = k+(s+t) by omega]

theorem product {X Y : Series (Block L)} (hX : ∀ l r, Graded s (X l r))
    (hY : ∀ l r, Graded t (Y l r)) (l r : ℕ) :
    Graded (s+t) ((X ⋆ᵢ Y) l r) :=
  sum (F := fun m => AuxTile.conv (X l m) (Y m r)) fun m _ => (hX l m).conv (hY m r)

end Graded

variable (U μ : ℝ) (B : Finset ℕ)

theorem graded_intervalT (l r : ℕ) : Graded 0 (intervalT (L := L) annihilator U B l r) :=
  theta_T (time_M _) (time_Y _ _ _)

theorem graded_W (l r : ℕ) : Graded 0 (W (L := L) annihilator U B l r) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h : l < r
    · have he := (graded_intervalT (L := L) U B l r).sub
        (Graded.sum (I := Finset.Ioo l r)
          (F := fun m => conv (W annihilator U B l m) (intervalT annihilator U B m r))
          fun m hm => (ih m (Finset.mem_Ioo.mp hm).2).conv (graded_intervalT U B m r))
      intro k
      rw [W_eq _ _ _ h]
      exact he k
    · intro k
      rw [W_empty _ _ _ (le_of_not_gt h), map_zero, smul_zero]

private theorem herm_neg (X : Block L) : herm (-X) = -herm X := by
  apply eq_neg_of_add_eq_zero_left
  rw [← herm_add, neg_add_cancel, herm_zero]

theorem graded_tile (l r : ℕ) : Graded 0 (W' (L := L) annihilator U B l r) := by
  intro k
  rw [W']
  split
  · next hk =>
    rw [theta_herm, graded_W U B l r k]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;>
      simp [pow_succ, herm_neg]
  · rw [map_zero, smul_zero]

theorem graded_rebuild (l r : ℕ) : Graded 0 (rebuild (L := L) annihilator U B l r) := by
  induction hn : r-l using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    by_cases h : l < r
    · have he := (graded_tile (L := L) U B l r).add
        (Graded.sum (I := Finset.Ioo l r)
          (F := fun m => conv (W' annihilator U B l m) (rebuild annihilator U B m r))
          fun m hm => (graded_tile U B l m).conv
            (ih (r-m) (by have := Finset.mem_Ioo.mp hm; omega) m rfl))
      intro k
      rw [rebuild_eq _ _ _ h]
      exact he k
    · intro k
      rw [rebuild_empty _ _ _ (le_of_not_gt h)]
      split
      · next hk => simp [hk]
      · rw [map_zero, smul_zero]

theorem graded_inverse (l r : ℕ) : Graded 0 (inverse (L := L) annihilator U B l r) := by
  have hd : Graded 0 ((δ : Series (Block L)) l r) := by
    intro k
    rw [δ]
    split
    · next h => simp [h.2]
    · rw [map_zero, smul_zero]
  exact hd.sub (graded_tile U B l r)

theorem graded_internal (l r : ℕ) :
    Graded 1 (AuxConvolution.internal (L := L) annihilator U μ l r) := by
  intro k
  unfold AuxConvolution.internal
  rw [theta_deriv (time_ham U μ l r), graded_rebuild U _ l r k, map_smul, Nat.add_zero,
    pow_succ, mul_neg_one, neg_smul]

theorem graded_ends (l r : ℕ) :
    Graded 1 (left (L := L) annihilator U l r) ∧ Graded 1 (right (L := L) annihilator U l r) := by
  have hs : theta (siteTwo (L := L) annihilator U l) = -siteTwo annihilator U l := by
    simp [siteTwo, theta_smul, theta_aux_spinAt]
  have ht : theta (siteThree (L := L) annihilator U l) = siteThree annihilator U l := by
    simp [siteThree, theta_smul, theta_aux_spinAt]
  have ha : theta (bondLeft (L := L) annihilator U l) = bondLeft annihilator U l := by
    simp [bondLeft, contactL, theta_smul, theta_contact, Complex.conj_I]
  have hb : theta (bondRight (L := L) annihilator U l) = bondRight annihilator U l := by
    simp [bondRight, contactR, theta_smul, theta_contact, Complex.conj_I]
  constructor <;> intro k <;>
    rcases k with _ | _ | _ | _ | k <;>
    simp [left, right, apply_ite theta, theta_herm, hs, ht, ha, hb, herm_neg, pow_succ]

theorem graded_residual (l r : ℕ) :
    Graded 1 (residual (L := L) annihilator U μ l r) := by
  have hv := graded_inverse (L := L) U (Finset.range L)
  have hw := graded_tile (L := L) U (Finset.range L)
  have hp (a b : ℕ) := (graded_ends (L := L) U a b).1
  have hq (a b : ℕ) := (graded_ends (L := L) U a b).2
  have hd := Graded.product (Graded.product hv (graded_internal U μ)) hv l r
  exact (((hd.sub (hp l r)).sub (hq l r)).add (Graded.product hw hp l r)).add
    (Graded.product hq hw l r)

end Hubbard.AuxReversal
