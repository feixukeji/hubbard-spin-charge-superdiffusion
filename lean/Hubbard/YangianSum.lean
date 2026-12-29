module

public import Hubbard.YangianOperators
public import Hubbard.LineCurrentOrbit
public import Hubbard.CurrentFlow

/-!
# Summation by parts in the zero-momentum space

The summation identity below retains the last coefficient, so that the
only additional condition on a finite cutoff is its vanishing at the
first omitted distance.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open Yangian

variable (p : Model)

def yangianA : LineHilbert p := vector p 0 (AOp_mem p 0)

def yangianC (r : ℕ) : LineHilbert p := vector p 0 (COp_mem p 0 r)

/-- The two current-spin products at separations r+1 on the right and
r on the left, measured from the left endpoint of the bond. -/
def yangianB (r : ℕ) : LineHilbert p :=
  vector p 0 (JSOp_mem p 0 ((r:ℤ)+1)) + vector p 0 (JSOp_mem p 0 (-(r:ℤ)))

/-- Equation (yang) on the actual thermal Hilbert space, summed up to
distance n. The factor in front of the current is determined by U. -/
def yangianY (w : ℕ → ℂ) (n : ℕ) : LineHilbert p :=
  (∑ i ∈ Finset.range n, w (i+1) • yangianC p (i+1)) +
    (w 1 / (p.U:ℂ)) • lineCurrent p .spin 0

def yangianTail (w : ℕ → ℂ) (n : ℕ) : LineHilbert p :=
  ∑ i ∈ Finset.range n, weightDiff w (i+1) • yangianB p (i+1)

def yangianDerivative (i : ℕ) : LineHilbert p :=
  if i = 0 then yangianB p 1 + yangianA p else yangianB p (i+1) - yangianB p i

theorem yangian_sum (w : ℕ → ℂ) (m : ℕ) :
    (∑ i ∈ Finset.range (m+1), w (i+1) • yangianDerivative p i) =
      yangianTail p w (m+1) + w (m+2) • yangianB p (m+1) + w 1 • yangianA p := by
  unfold yangianTail
  induction m with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, yangianDerivative, ite_true, weightDiff,
      Nat.reduceAdd, sub_smul, smul_add]
    abel
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := m+1)
      (f := fun i => weightDiff w (i+1) • yangianB p (i+1))]
    simp only [yangianDerivative, Nat.succ_ne_zero, ite_false, weightDiff, sub_smul,
      smul_sub, show m+2 = m+1+1 by omega]
    abel

theorem yangian_cancel (hU : p.U ≠ 0) (w : ℕ → ℂ) (m : ℕ) (hw : w (m+2) = 0) :
    (∑ i ∈ Finset.range (m+1), w (i+1) • yangianDerivative p i) +
      (w 1 / (p.U:ℂ)) • (-(p.U:ℂ) • yangianA p) = yangianTail p w (m+1) := by
  rw [yangian_sum, hw, zero_smul, add_zero, smul_smul, mul_neg,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hU), neg_smul, add_neg_cancel_right]

end Hubbard.Line
