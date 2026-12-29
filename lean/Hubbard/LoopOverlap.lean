module

public import Hubbard.Motion
import Mathlib.Data.Int.Basic

/-!
# The alternating crossing calculation for singly occupied loops

The geometric part of the loop argument is represented by an oriented list of
crossings. Once the signs alternate and the innermost crossing is positive,
its signed count is either zero or one. This file isolates that finite
combinatorial step from the Hubbard path measure and the thermodynamic limit.
-/

@[expose] public section
namespace Hubbard

def alternatingSign (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

lemma alternatingSign_succ (k : ℕ) : alternatingSign (k + 1) = - alternatingSign k := by
  unfold alternatingSign
  by_cases h : k % 2 = 0
  · have h' : (k + 1) % 2 = 1 := by omega
    simp [h, h']
  · have h0 : k % 2 = 1 := by omega
    have h' : (k + 1) % 2 = 0 := by omega
    simp [h0, h']

lemma alternatingSum (n : ℕ) :
    Finset.sum (Finset.range n) alternatingSign = if Even n then 0 else 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases h : Even n
      · have hmod := Nat.even_iff.mp h
        simp [alternatingSign, hmod, Nat.even_add_one, h]
      · have hodd : Odd n := Nat.not_even_iff_odd.mp h
        have hmod := Nat.odd_iff.mp hodd
        simp [alternatingSign, hmod, Nat.even_add_one, h]

/-- A time-slice crossing list after orienting the loop at its innermost site. -/
structure OrientedCrossings where
  count : ℕ
  sign : ℕ → ℤ
  zero : ∀ k, k < count → sign k = alternatingSign k

lemma OrientedCrossings.total (c : OrientedCrossings) :
    Finset.sum (Finset.range c.count) c.sign = if Even c.count then 0 else 1 := by
  rw [show (Finset.sum (Finset.range c.count) c.sign) =
      Finset.sum (Finset.range c.count) alternatingSign by
    apply Finset.sum_congr rfl
    intro k hk
    exact c.zero k (Finset.mem_range.mp hk)]
  exact alternatingSum c.count

lemma OrientedCrossings.nonneg (c : OrientedCrossings) :
    0 ≤ Finset.sum (Finset.range c.count) c.sign := by
  rw [c.total]
  split <;> omega

lemma OrientedCrossings.le_one (c : OrientedCrossings) :
    Finset.sum (Finset.range c.count) c.sign ≤ 1 := by
  rw [c.total]
  split <;> omega

lemma OrientedCrossings.eq_zero_or_one (c : OrientedCrossings) :
    Finset.sum (Finset.range c.count) c.sign = 0 ∨
      Finset.sum (Finset.range c.count) c.sign = 1 := by
  rw [c.total]
  split <;> simp_all

/-- The two consistent spin assignments on one loop, encoded by a global sign. -/
def loopLabel (b : Bool) : ℤ := if b then 1 else -1

def loopCrossing (c : OrientedCrossings) (b : Bool) (k : ℕ) : ℤ :=
  loopLabel b * c.sign k

def signedOverlap (c : OrientedCrossings) (b : Bool) : ℤ :=
  loopLabel b * Finset.sum (Finset.range c.count) (loopCrossing c b)

lemma loopCrossing_flip (c : OrientedCrossings) (b : Bool) (k : ℕ) :
    loopCrossing c b k = loopLabel b * c.sign k := rfl

lemma signedOverlap_eq_total (c : OrientedCrossings) (b : Bool) :
    signedOverlap c b = Finset.sum (Finset.range c.count) c.sign := by
  unfold signedOverlap loopCrossing
  cases b <;> simp [loopLabel, Finset.mul_sum]

def signedOverlapMean (c : OrientedCrossings) : ℚ :=
  ((signedOverlap c true : ℚ) + signedOverlap c false) / 2

lemma signedOverlapMean_eq_total (c : OrientedCrossings) :
    signedOverlapMean c = ((Finset.sum (Finset.range c.count) c.sign : ℤ) : ℚ) := by
  unfold signedOverlapMean
  rw [signedOverlap_eq_total, signedOverlap_eq_total]
  norm_num

lemma signedOverlapMean_nonneg (c : OrientedCrossings) :
    0 ≤ signedOverlapMean c := by
  rw [signedOverlapMean_eq_total]
  exact_mod_cast c.nonneg

lemma signedOverlapMean_le_one (c : OrientedCrossings) :
    signedOverlapMean c ≤ 1 := by
  rw [signedOverlapMean_eq_total]
  exact_mod_cast c.le_one

end Hubbard
