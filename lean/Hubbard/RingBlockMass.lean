module

public import Hubbard.RingBlockMassSpan

/-!
# Uniform physical masses for order reduction

For a current insertion first translate each bond to the origin. This
keeps the current on the left. The translation and the displacement of
the second factor then parametrize its two independent offsets bijectively.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingMarked
open Fock CARTrace RingWindow RingMixed Finset

variable {n : ℕ} [NeZero n] (p : Model) {B : ℝ}
  {X Y : Chain.Space (2*n)} {t t' : Bool}

namespace BlockMass

theorem current_expand (X : Chain.Space (2*n)) :
    ringExpect p (total .spin n * X) =
      ∑ s : Fin (2*n), ringExpect p (RingWindow.bond .spin n 0 * ringShift s X) := by
  rw [← bond_total, RingLeadingCurrent.total, Finset.sum_mul, ringExpect_finsetSum]
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.neg (Fin (2*n)))
    (fun s => ringExpect p (RingWindow.bond .spin n 0 * ringShift s X)))
  refine sum_congr rfl fun s _ => ?_
  rw [← ringShift_expect p (-s), map_mul, ← ringShift_add, neg_add_cancel, ringShift_zero]
  rfl

private def pairEquiv (n : ℕ) [NeZero n] :
    (Fin (2*n) × Fin (2*n)) ≃ (Fin 2 → Fin (2*n)) where
  toFun z := ![z.2, z.2+z.1]
  invFun f := (f 1 - f 0, f 0)
  left_inv z := by simp
  right_inv f := by funext i; fin_cases i <;> simp

private theorem current_single (hn : 6 ≤ n) (hB : 2 ≤ B) (hx : Letter p B t 2 X) :
    ‖ringExpect p (total .spin n * X)‖ ≤ 7 * ringSpanCost p 6 B 1 := by
  rw [current_expand]
  refine (norm_sum_le ..).trans (le_trans ?_ (one_sum p
    (evenAlg_le (bond_local (by omega : 2 ≤ n))) ((norm_ringCurrent .spin _ _).trans hB)
    (ring_centered p .spin _ _) hx.1 hx.2.1))
  exact sum_le_sum fun i _ => le_mul_of_one_le_left (norm_nonneg _)
    (by linarith [Nat.cast_nonneg (α := ℝ) (coord i).natAbs])

private theorem current_pair (hn : 6 ≤ n) (hB : 2 ≤ B)
    (hx : Letter p B t 1 X) (hy : Letter p B t' 1 Y) :
    ∑ r : Fin (2*n), (7 + ((coord r).natAbs : ℝ)) *
      ‖ringExpect p (total .spin n * (X * ringShift r Y))‖ ≤
      7 * ringSpanCost p 6 B 2 := by
  let J := RingWindow.bond .spin n 0
  let W := fun r : Fin (2*n) => 7 + ((coord r).natAbs : ℝ)
  have he := two_sum p (evenAlg_le (bond_local (by omega : 2 ≤ n)))
    ((norm_ringCurrent .spin _ _).trans hB) (ring_centered p .spin _ _)
    hx.1 hx.2.1 (hx.2.2.2.2.1 (.inl rfl)) hy.1 hy.2.1 (hy.2.2.2.2.1 (.inl rfl))
  refine le_trans ?_ he
  calc
    _ ≤ ∑ r : Fin (2*n), ∑ s : Fin (2*n),
        W r * ‖ringExpect p (J * (ringShift s X * ringShift (s+r) Y))‖ := by
      refine sum_le_sum fun r _ => ?_
      rw [current_expand, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans_eq ?_) (by positivity)
      exact sum_congr rfl fun s _ => by rw [map_mul, ← ringShift_add]
    _ = _ := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (pairEquiv n) _ _ fun z => ?_
      simp [pairEquiv, W, J]

end BlockMass

/-- A common constant for an ordinary block and a block carrying the
total current. The weight is one plus the anchor margin `6 + |coord r|`. -/
def blockCost (p : Model) (B : ℝ) : ℝ :=
  B + 7 * |ringSpanCost p 6 B 1| + 7 * |ringSpanCost p 6 B 2|

theorem blockCost_pos (hB : 2 ≤ B) : 0 < blockCost p B := by
  unfold blockCost
  linarith [abs_nonneg (ringSpanCost p 6 B 1), abs_nonneg (ringSpanCost p 6 B 2)]

theorem single_mass (hn : 6 ≤ n) (hB : 2 ≤ B) (b : Bool) (hx : Letter p B t 2 X) :
    ‖observe p b X‖ ≤ blockCost p B := by
  have ha := abs_nonneg (ringSpanCost p 6 B 1)
  have hb := abs_nonneg (ringSpanCost p 6 B 2)
  unfold blockCost
  cases b
  · simp only [observe, insertCurrent, Bool.false_eq_true, ite_false, one_mul]
    exact (ringExpect_contract p _).trans (hx.2.1.trans (by linarith))
  · exact (BlockMass.current_single p hn hB hx).trans (by
      linarith [le_abs_self (ringSpanCost p 6 B 1)])

theorem pair_mass (hn : 6 ≤ n) (hB : 2 ≤ B) (b : Bool)
    (hx : Letter p B t 1 X) (hy : Letter p B t' 1 Y) :
    ∑ r : Fin (2*n), (7 + ((coord r).natAbs : ℝ)) * ‖observe p b (X * ringShift r Y)‖ ≤
      blockCost p B := by
  have ha := abs_nonneg (ringSpanCost p 6 B 1)
  have hb := abs_nonneg (ringSpanCost p 6 B 2)
  unfold blockCost
  cases b
  · simp only [observe, insertCurrent, Bool.false_eq_true, ite_false, one_mul]
    exact (BlockMass.one_sum p (evenAlg_le hx.1) hx.2.1 (hx.2.2.2.2.1 (.inl rfl))
      hy.1 hy.2.1).trans (by linarith [le_abs_self (ringSpanCost p 6 B 1)])
  · exact (BlockMass.current_pair p hn hB hx hy).trans (by
      linarith [le_abs_self (ringSpanCost p 6 B 2)])

theorem block_mass (B : ℝ) (hB : 2 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 6 ≤ n → ∀ (b t t' : Bool)
      (X Y : Chain.Space (2*n)),
      (Letter p B t 2 X → ‖observe p b X‖ ≤ C) ∧
      (Letter p B t 1 X → Letter p B t' 1 Y →
        ∑ r : Fin (2*n), (7 + ((coord r).natAbs : ℝ)) * ‖observe p b (X * ringShift r Y)‖ ≤ C) :=
  ⟨blockCost p B, blockCost_pos p hB, fun _ _ hn b _ _ _ _ =>
    ⟨single_mass p hn hB b, pair_mass p hn hB b⟩⟩

end Hubbard.Line.RingMarked
