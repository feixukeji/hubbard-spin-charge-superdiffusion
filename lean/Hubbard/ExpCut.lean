module

public import Hubbard.ExpCutCore
public import Hubbard.ExpLocality
public import Hubbard.CutCore
import Mathlib.Tactic.Module

/-!
# One-bond changes of the finite-volume Gibbs matrix

The interaction already includes the sign and inverse temperature. A missing
bond or a repeated deletion contributes the zero perturbation, so the bounds
continue to apply uniformly in the set of earlier cuts.
-/

@[expose] public section
noncomputable section
open NormedSpace
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator

namespace Hubbard.ExpLocality

variable {n : Type*} [Fintype n] [DecidableEq n] {h : ℤ → Matrix n n ℂ}

/-- Exponential of an arbitrary Hermitian matrix is positive definite. -/
theorem exp_posDef {H : Matrix n n ℂ} (hs : star H = H) : (exp H).PosDef := by
  let B := (1/2 : ℂ) • H
  have hb : star B = B := by simp [B, star_smul, hs]
  have ht : B + B = H := by unfold B; module
  have he : exp H = (exp B)ᴴ * exp B := by
    rw [← Matrix.exp_conjTranspose, ← Matrix.star_eq_conjTranspose, hb,
      ← Matrix.exp_add_of_commute B B (Commute.refl _), ht]
  rw [he]
  apply Matrix.PosDef.conjTranspose_mul_self
  exact Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_exp B)

theorem cutWeight_posDef (S : Finset ℤ) (a : ℤ) (D : Finset ℕ)
    (hs : ∀ i, star (h i) = h i) : (cutWeight h S a D).PosDef := by
  apply exp_posDef
  rw [star_sum]
  exact Finset.sum_congr rfl fun i _ => hs i

/-- The effective perturbation of the exponent when the chosen bond is cut. -/
def cutChange (h : ℤ → Matrix n n ℂ) (T : Finset ℤ) (j : ℤ) : Matrix n n ℂ :=
  if j ∈ T then -h j else 0

theorem cutChange_le (T : Finset ℤ) (j : ℤ) {K : ℝ} (hK : 0 ≤ K)
    (hh : ∀ i, ‖h i‖ ≤ K) : ‖cutChange h T j‖ ≤ K := by
  unfold cutChange
  split
  · rw [norm_neg]
    exact hh j
  · rw [norm_zero]
    exact hK

theorem cutChange_commute (T : Finset ℤ) (j : ℤ)
    (hc : ∀ i k, 1 < |i-k| → Commute (h i) (h k)) :
    ∀ i, 1 < |i-j| → Commute (h i) (cutChange h T j) := by
  intro i hi
  unfold cutChange
  split
  · exact (hc i j hi).neg_right
  · exact Commute.zero_right _

theorem cutWeight_insert (h : ℤ → Matrix n n ℂ) (S : Finset ℤ) (a : ℤ)
    (D : Finset ℕ) (c : ℕ) :
    cutWeight h S a (insert c D) =
      exp ((∑ i ∈ cutSet S a D, h i) + cutChange h (cutSet S a D) (a+c)) := by
  rw [cutWeight, cutSet_insert]
  congr 1
  unfold cutChange
  split
  · rename_i hi
    exact eq_add_neg_of_add_eq (Finset.sum_erase_add _ h hi)
  · rename_i hi
    rw [Finset.erase_eq_of_notMem hi, add_zero]

theorem cut_ratio (h : ℤ → Matrix n n ℂ) (S : Finset ℤ) (a : ℤ)
    (D : Finset ℕ) (c : ℕ) :
    Cut.ratio (cutWeight h S a) D c =
      exp ((∑ i ∈ cutSet S a D, h i) + cutChange h (cutSet S a D) (a+c)) *
        exp (-(∑ i ∈ cutSet S a D, h i)) := by
  rw [Cut.ratio, cutWeight_insert, cutWeight, Matrix.exp_neg]

omit [Fintype n] [DecidableEq n] in
theorem cutChange_insert (h : ℤ → Matrix n n ℂ) (S : Finset ℤ) (a : ℤ)
    (D : Finset ℕ) {k c : ℕ} (hk : k < c) :
    cutChange h (cutSet S a (insert k D)) (a+c) = cutChange h (cutSet S a D) (a+c) := by
  have hne : a + (c : ℤ) ≠ a + (k : ℤ) := by omega
  simp only [cutChange, cutSet_insert, Finset.mem_erase, and_iff_right hne]

theorem cutSet_agree (S : Finset ℤ) (a : ℤ) (D : Finset ℕ)
    {k c : ℕ} (hk : k < c) (i : ℤ) (hi : |i - (a+c)| < ((c-k : ℕ) : ℤ)) :
    i ∈ cutSet S a D ↔ i ∈ cutSet S a (insert k D) := by
  have h₁ := (abs_lt.mp hi).1
  have hne : i ≠ a + (k : ℤ) := by omega
  rw [cutSet_insert, Finset.mem_erase, and_iff_right hne]

/-- Uniform estimates for all patterns of bond cuts in a one-dimensional
finite matrix chain. No translation invariance or lower bound on the
number of sites is needed. -/
theorem cut_estimates [Nonempty n] (S : Finset ℤ) (a : ℤ) (N : ℕ) {K : ℝ}
    (hK : 0 ≤ K) (hh : ∀ i, ‖h i‖ ≤ K)
    (hc : ∀ i j, 1 < |i-j| → Commute (h i) (h j)) (hs : ∀ i, star (h i) = h i) :
    Cut.Estimates (cutWeight h S a) N (bound K) where
  pos D _ := cutWeight_posDef S a D hs
  bound D _ c _ := by
    rw [cut_ratio]
    exact perturb_le _ hK hh hc (cutChange_le _ _ hK hh) (cutChange_commute _ _ hc)
  rev D _ c _ := by
    rw [cutWeight_insert, cutWeight, ← Matrix.exp_neg]
    exact inverse_le _ hK hh hc (cutChange_le _ _ hK hh) (cutChange_commute _ _ hc)
  locality D _ c _ k hk := by
    rw [cut_ratio, cut_ratio, cutChange_insert h S a D hk]
    exact perturb_sub_le _ _ _ hK hh hc (cutChange_le _ _ hK hh)
      (cutChange_commute _ _ hc) (cutSet_agree S a D hk)

end Hubbard.ExpLocality
