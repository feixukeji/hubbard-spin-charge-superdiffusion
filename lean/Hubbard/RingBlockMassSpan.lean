module

public import Hubbard.RingObservation
public import Hubbard.RingCumulantSpan
public import Hubbard.CumulantLow

/-!
# Ordered block estimates in the coordinates of the labelled ring

Use the first span moment for a fixed anchor with one or two translated
factors. The distance between the two factors is the centred distance on
the ring, including when the difference wraps around the seam.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingMarked.BlockMass
open Fock CARTrace RingWindow RingMixed Cumulant Finset

variable {n k : ℕ} [NeZero n] {B : ℝ} (p : Model)

private def offsetsEquiv (n k : ℕ) [NeZero n] :
    (Fin k → Fin (2*n)) ≃ (Fin k → ↥(offsets n)) where
  toFun f i := ⟨coord (f i), coord_mem _⟩
  invFun f i := ((f i).val : Fin (2*n))
  left_inv f := funext fun i => cast_coord (f i)
  right_inv f := funext fun i => Subtype.ext (coord_cast (f i).property)

theorem coord_sub (x y : Fin (2*n)) :
    (coord (y-x)).natAbs ≤ (coord y).natAbs + (coord x).natAbs := by
  have h := (place_abs (coord_mem y) (y := -coord x) (R := (coord x).natAbs) (by simp)).2
  rw [place, Int.cast_add, Int.cast_add, Int.cast_natCast, Int.cast_neg,
    cast_coord, cast_coord, ← sub_eq_add_neg] at h
  exact h

private lemma le_span (f : Fin k → ℤ) (i : Fin k) :
    ((f i).natAbs : ℝ) ≤ ringSpan f := by
  let s := insert 0 (univ.image f)
  have hs : s.Nonempty := ⟨0, mem_insert_self ..⟩
  have hi : f i ∈ s := mem_insert_of_mem (mem_image_of_mem f (mem_univ i))
  have h₀ : (0 : ℤ) ∈ s := mem_insert_self ..
  have h : |f i| ≤ s.max' hs - s.min' hs := by
    have := le_max' s _ hi
    have := min'_le s _ hi
    have := le_max' s _ h₀
    have := min'_le s _ h₀
    rw [abs_le]
    omega
  change ((f i).natAbs : ℝ) ≤ (s.max' hs : ℝ) - (s.min' hs : ℝ)
  rw [← Int.cast_natCast, Int.natCast_natAbs, ← Int.cast_sub]
  exact Int.cast_le.mpr h

private lemma distance_le_span (f : Fin 2 → Fin (2*n)) :
    7 + ((coord (f 1 - f 0)).natAbs : ℝ) ≤ 7 * (1 + ringSpan (fun i => coord (f i))) := by
  have h : ((coord (f 1 - f 0)).natAbs : ℝ) ≤
      ((coord (f 1)).natAbs : ℝ) + (coord (f 0)).natAbs := by
    exact_mod_cast coord_sub (f 0) (f 1)
  linarith [le_span (fun i => coord (f i)) 0, le_span (fun i => coord (f i)) 1,
    ringSpan_nonneg (fun i => coord (f i))]

variable {A X Y : Chain.Space (2*n)}

/-- A version of the ordered span estimate with independent ring labels. -/
theorem span_sum (ha : A ∈ evenSupp n (box 6 : Set ℤ)) (ha' : ‖A‖ ≤ B)
    (P : Fin k → Chain.Space (2*n))
    (hP : ∀ i, P i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box 6})
    (hb : ∀ i, ‖P i‖ ≤ B) :
    ∑ f : Fin k → Fin (2*n), (1 + ringSpan (fun i => coord (f i))) *
      ‖ordered (ringExpect p) A (fun i => ringShift (f i) (P i)) univ‖ ≤
      ringSpanCost p 6 B k := by
  let F := fun i (x : ℤ) => ringShift (x : Fin (2*n)) (P i)
  have hx (i) (x : ℤ) (h : x ∈ offsets n) :
      F i x ∈ evenAlg annihilator (ringShell n x 6) :=
    shift_support _ (fun j hj => ringShell_mem h j hj) (hP i)
  have hn (i) (x : ℤ) (_ : x ∈ offsets n) : ‖F i x‖ ≤ B :=
    (StarAlgEquiv.norm_map _ _).le.trans (hb i)
  refine le_trans (le_of_eq ?_) (ring_ordered_span_sum p (NeZero.pos n) ha ha' hx hn)
  refine Fintype.sum_equiv (offsetsEquiv n k) _ _ fun f => ?_
  simp only [offsetsEquiv, Equiv.coe_fn_mk, F, cast_coord]

private def oneEquiv (n : ℕ) : Fin (2*n) ≃ (Fin 1 → Fin (2*n)) where
  toFun x _ := x
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := by funext i; exact congrArg f (Subsingleton.elim _ _)

/-- Only the anchor has to be centred for the ordered second cumulant. -/
theorem one_sum (ha : A ∈ evenSupp n (box 6 : Set ℤ)) (ha' : ‖A‖ ≤ B)
    (ha₀ : ringExpect p A = 0)
    (hx : X ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box 6}) (hx' : ‖X‖ ≤ B) :
    ∑ r : Fin (2*n), (7 + ((coord r).natAbs : ℝ)) *
      ‖ringExpect p (A * ringShift r X)‖ ≤ 7 * ringSpanCost p 6 B 1 := by
  have hu : (univ : Finset (Fin 1)) = {0} := by decide
  have he := span_sum p ha ha' (fun _ : Fin 1 => X) (fun _ => hx) (fun _ => hx')
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 7))
  rw [Finset.mul_sum, ← Equiv.sum_comp (oneEquiv n)]
  refine sum_le_sum fun r _ => ?_
  simp only [oneEquiv, Equiv.coe_fn_mk, hu, ordered_one ha₀, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h := le_span (fun _ : Fin 1 => coord r) 0
  linarith [ringSpan_nonneg (fun _ : Fin 1 => coord r)]

/-- Two centred factors in their original order, with the weight measured
between them rather than from the fixed anchor. -/
theorem two_sum (ha : A ∈ evenSupp n (box 6 : Set ℤ)) (ha' : ‖A‖ ≤ B)
    (ha₀ : ringExpect p A = 0)
    (hx : X ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box 6}) (hx' : ‖X‖ ≤ B)
    (hx₀ : ringExpect p X = 0)
    (hy : Y ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box 6}) (hy' : ‖Y‖ ≤ B)
    (hy₀ : ringExpect p Y = 0) :
    ∑ f : Fin 2 → Fin (2*n), (7 + ((coord (f 1 - f 0)).natAbs : ℝ)) *
      ‖ringExpect p (A * (ringShift (f 0) X * ringShift (f 1) Y))‖ ≤
      7 * ringSpanCost p 6 B 2 := by
  let P : Fin 2 → Chain.Space (2*n) := ![X,Y]
  have hP (i) : P i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box 6} := by
    fin_cases i
    · exact hx
    · exact hy
  have hb (i) : ‖P i‖ ≤ B := by
    fin_cases i
    · exact hx'
    · exact hy'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (span_sum p ha ha' P hP hb)
    (by norm_num : (0 : ℝ) ≤ 7))
  rw [Finset.mul_sum]
  refine sum_le_sum fun f _ => ?_
  have hc (i) : ringExpect p (ringShift (f i) (P i)) = 0 := by
    rw [ringShift_expect]
    fin_cases i
    · exact hx₀
    · exact hy₀
  rw [ordered_three ha₀ hc, ← mul_assoc (7 : ℝ)]
  exact mul_le_mul_of_nonneg_right (distance_le_span f) (norm_nonneg _)

end Hubbard.Line.RingMarked.BlockMass
