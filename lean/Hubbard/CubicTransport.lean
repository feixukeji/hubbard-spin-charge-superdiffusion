module

public import Hubbard.CubicShift
import Mathlib.Tactic.Abel


/-!
# Moving the derivatives of the two spins in the cross product

The shifted strict half-planes give four coefficients. The interior
cancels on both ends of the current bond. The remaining adjacent-pair
term is retained for cancellation with the interaction in (dj).
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic

def ordered (G : Kernel) (i j k : ℤ) : ℂ := if i < j then G i j k else 0
def far (G : Kernel) (i j k : ℤ) : ℂ := if i+1 < j then G i j k else 0

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {s : Finset ℤ} {G : Kernel}

def crossDiff (v : ℤ → ℤ → V) (a : ℤ → V) (i j : ℤ) : V :=
  if i+1 = j then v (i-1) j + v j i + a i
  else v (i-1) j + v j i - (v i j + v (j-1) i)

theorem cross_split (G : Kernel) (k : ℤ) (v : ℤ → ℤ → V) (a : ℤ → V) (i j : ℤ) :
    ordered G i j k • crossDiff v a i j =
    ordered G i j k • v (i-1) j + ordered G i j k • v j i -
      far G i j k • v i j - far G i j k • v (j-1) i +
      (if i+1 = j then F G i k • a i else 0) := by
  by_cases h : i+1 = j
  · subst j
    simp [ordered,crossDiff,far,F,smul_add]
  by_cases h' : i < j
  · simp [ordered,crossDiff,far,h,h',show i+1 < j by omega,smul_sub,smul_add]
    abel
  · simp [ordered,crossDiff,far,h,h',show ¬i+1 < j by omega]

theorem off_eq (hG : Symmetric G) (x y k : ℤ) :
    ordered G (x+1) y k + ordered G y x k - far G x y k - far G y (x+1) k =
      off G x y k := by
  by_cases hx : y = x
  · subst y; simp [ordered,far,off]
  by_cases hx' : y = x+1
  · subst y; simp [ordered,far,off]
  rcases lt_or_ge y x with h | h
  · simp [ordered,far,off,sign,diff,hx,hx',h,show ¬x+1 < y by omega,
      show ¬x < y by omega, hG.swap y x k, hG.swap y (x+1) k]

  · simp [ordered,far,off,sign,diff,hx,hx',show ¬y < x by omega,
      show x < y by omega,show x+1 < y by omega]

theorem sum_left (hs : Covers s G) (k : ℤ) (v : ℤ → ℤ → V) :
    ∑ i ∈ s, ∑ j ∈ s, ordered G i j k • v (i-1) j =
    ∑ i ∈ s, ∑ j ∈ s, ordered G (i+1) j k • v i j := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => shift (fun i => ordered G i j k) (fun i => v i j) ?_
  intro i hi
  exact hs i j k (by intro h; exact hi (by simp [ordered,h]))

theorem sum_right (hs : Covers s G) (hG : Symmetric G) (k : ℤ) (v : ℤ → ℤ → V) :
    ∑ i ∈ s, ∑ j ∈ s, far G i j k • v (j-1) i =
    ∑ i ∈ s, ∑ j ∈ s, far G j (i+1) k • v i j := by
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => shift (fun i => far G j i k) (fun i => v i j) ?_
  intro i hi
  exact hs.second hG j i k (by intro h; exact hi (by simp [far,h]))

theorem sum_contact (hs : Covers s G) (hG : Symmetric G) (k : ℤ) (a : ℤ → V) :
    ∑ i ∈ s, ∑ j ∈ s, (if i+1 = j then F G i k • a i else 0) =
      ∑ i ∈ s, F G i k • a i := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  split
  · rfl
  · rename_i h
    have hz : F G i k = 0 := by
      by_contra hh
      exact h (hs.second hG i (i+1) k hh).1
    rw [hz, zero_smul]

theorem cross_sum (hs : Covers s G) (hG : Symmetric G) (k : ℤ)
    (v : ℤ → ℤ → V) (a : ℤ → V) :
    ∑ i ∈ s, ∑ j ∈ s, ordered G i j k • crossDiff v a i j =
      (∑ x ∈ s, ∑ y ∈ s, off G x y k • v x y) +
      ∑ x ∈ s, F G x k • a x := by
  have hswap : (∑ i ∈ s, ∑ j ∈ s, ordered G i j k • v j i) =
      ∑ x ∈ s, ∑ y ∈ s, ordered G y x k • v x y := Finset.sum_comm
  simp only [cross_split, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_left hs k v, hswap, sum_right hs hG k v, sum_contact hs hG k a]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← add_smul, ← sub_smul, off_eq hG]

theorem last_sum (hs : Covers s G) (hG : Symmetric G) (v : ℤ → ℤ → ℤ → V) :
    ∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, ordered G i j k • (v i j (k-1) - v i j k) =
    ∑ x ∈ s, ∑ i ∈ s, ∑ j ∈ s,
      (if i < j then diff G x i j else 0) • v i j x := by
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [difference (s := s) (fun k => ordered G i j k) (v i j) (fun k hk =>
    hs.third hG i j k (by intro h; exact hk (by simp [ordered,h])))]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : i < j <;> simp [ordered,diff,h,hG.cycle i j x,hG.cycle i j (x+1)]

end Hubbard.Line.Cubic
