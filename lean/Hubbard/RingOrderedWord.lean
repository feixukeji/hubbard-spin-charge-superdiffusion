module

public import Hubbard.RingOrderEstimate
public import Hubbard.RingAssignmentPerm

/-!
# The leading expression for a fixed family of ordered rows

After averaging over permutations, the remaining label of a degree-two
block is its time in the ordered integral. Both occurrences in the same
row must therefore be consecutive. The time volume is `1 / P!`.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingPlace
open Finset RingMarked

variable {k n P : ℕ} [NeZero n] (p : Model) {row width q : Fin k → ℕ}
  {A : Fin k → Chain.Space (2*n)} {B : ℝ} {t : Fin k → Bool}

open Classical in
def orderedSum (row q : Fin k → ℕ) (F : Bool → Finset (Fin k) → ℂ)
    (P : ℕ) (b : Bool) :=
  (∑ g ∈ RingAssignment.good q P with Ordered row g, evaluate b F g) / (P.factorial:ℂ)

theorem orderedSum_eq (row q : Fin k → ℕ) (A : Fin k → Chain.Space (2*n)) (P : ℕ) (b : Bool) :
    orderedSum row q (weight p row A) P b = assignmentSum p row q A P b / (P.factorial:ℂ)^2 := by
  classical
  have h : assignmentSum p row q A P b =
      (P.factorial:ℂ) * (∑ g ∈ RingAssignment.good q P with Ordered row g,
        evaluate b (weight p row A) g) := by
    cases b
    · simp only [assignmentSum,evaluate_false]
      exact RingAssignment.sum_orders_prod row q P (weight p row A false)
    · simp only [assignmentSum,evaluate_true]
      exact RingAssignment.sum_orders_marked row q P (weight p row A false) (weight p row A true)
  have hf : (P.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [orderedSum,h]
  field_simp

def rowWord (row width q : Fin k → ℕ) (A : Fin k → Chain.Space (2*n)) :=
  scale n (∑ i, q i) • weighted A (mask row width)

omit [NeZero n] in
theorem mask_le (row width : Fin k → ℕ) (f : Fin k → Fin (2*n)) :
    ‖mask row width f‖ ≤ 1 := by
  unfold mask
  split <;> simp

theorem odd_bound (hn : 6 ≤ n) (hB : 2 ≤ B) (b : Bool)
    (ha : ∀ i, Letter p B (t i) (q i) (A i)) (ho : Odd (∑ i, q i)) :
    ‖observe p b (rowWord row width q A)‖ ≤ obsCost p B k * ((2*n:ℕ):ℝ)^(-1/2:ℝ) := by
  have hq (i) : 0 < q i := (ha i).2.2.1
  have h₀ : 0 < ∑ i, q i := by rw [Nat.odd_iff] at ho; omega
  have he (f) : mainTerm p b A q f = 0 := by
    rw [mainTerm]
    split
    · exact RingAssignment.leadingCurrent_odd _ _ _ hq ho _
    · exact RingAssignment.leading_odd _ _ _ hq ho
  have h := word_approx b (by omega : 2 ≤ n) hB ha h₀ (mask_le row width)
  simpa only [modelSum,he,mul_zero,sum_const_zero,sub_zero,rowWord] using h

theorem even_bound (hn : 6 ≤ n) (hB : 2 ≤ B) (hp : 1 ≤ P) (b : Bool)
    (ha : ∀ i, Letter p B (t i) (q i) (A i)) (hd : ∑ i, q i = 2*P)
    (h₁ : ∀ i, q i = 1 → width i = 1) (hw : ∀ i, width i ≤ 6) :
    ‖observe p b (rowWord row width q A) - orderedSum row q (weight p row A) P b‖ ≤
      obsCost p B k * ((2*n:ℕ):ℝ)^(-1/2:ℝ) +
        (P:ℝ)^k * labelError p B P / ((2*n:ℕ):ℝ) := by
  rw [orderedSum_eq]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (modelSum p b A q (mask row width)) _).trans ?_
  exact add_le_add (word_approx b (by omega : 2 ≤ n) hB ha (by omega) (mask_le row width))
    (normalized_assignments p hn hB hp b ha hd h₁ hw)

def leadingValue (row q : Fin k → ℕ) (F : Bool → Finset (Fin k) → ℂ) (b : Bool) : ℂ :=
  if Even (∑ i, q i) then orderedSum row q F ((∑ i, q i)/2) b else 0

def errorCost (p : Model) (B : ℝ) (k D : ℕ) :=
  obsCost p B k + ((D/2:ℕ):ℝ)^k * labelError p B (D/2)

/-- No separation conditions are imposed on the position sum on the
left. The right side of the approximation uses just the ordered block
labels and the local singleton and pair weights. -/
theorem ordered_word (hn : 6 ≤ n) (hB : 2 ≤ B) (b : Bool)
    (ha : ∀ i, Letter p B (t i) (q i) (A i)) (hd : 0 < ∑ i, q i)
    (h₁ : ∀ i, q i = 1 → width i = 1) (hw : ∀ i, width i ≤ 6) :
    ‖observe p b (rowWord row width q A) - leadingValue row q (weight p row A) b‖ ≤
      errorCost p B k (∑ i, q i) * ((2*n:ℕ):ℝ)^(-1/2:ℝ) := by
  have hL : 1 ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*n)
  have hc := blockCost_pos p hB
  rw [errorCost,add_mul,leadingValue]
  split
  · next he =>
      rw [Nat.even_iff] at he
      have h : ∑ i, q i = 2*((∑ i, q i)/2) := by omega
      refine (even_bound p hn hB (by omega) b ha h h₁ hw).trans (add_le_add le_rfl ?_)
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ (by unfold labelError; positivity)
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  · next he =>
      rw [sub_zero]
      exact (odd_bound p hn hB b ha (Nat.not_even_iff_odd.mp he)).trans
        (le_add_of_nonneg_right (by unfold labelError; positivity))

end Hubbard.Line.RingPlace
