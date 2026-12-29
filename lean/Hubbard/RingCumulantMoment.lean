module

public import Hubbard.RingCumulantDecay

/-!
# Moment bounds for centred local sums on the even ring

Group the ordered moment expansion by the block containing the first
factor. Translation invariance supplies one free centre, and centring
kills the singleton block. Each additional free centre therefore needs
at least two more factors.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Cumulant Finset RingWindow

variable (p : Model) {n R : ℕ} {B : ℝ}
  {A : Chain.Space (2*n)} {X : ℤ → Chain.Space (2*n)}

def ringMomentCost (R : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ∑ T ∈ (univ : Finset (Fin k)).powerset,
      ringCumulantCost p R B T.card * ringMomentCost R B (k-T.card)
termination_by k => k

theorem ringMomentCost_nonneg (hB : 0 ≤ B) (R k : ℕ) : 0 ≤ ringMomentCost p R B k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [ringMomentCost]; exact zero_le_one
    | succ k =>
      rw [ringMomentCost]
      exact sum_nonneg fun T _ =>
        mul_nonneg (ringCumulantCost_nonneg p hB _ _) (ih (k-T.card) (by omega))

theorem ring_reconstruct (k : ℕ) (A Y : Chain.Space (2*n)) :
    ringExpect p (A * Y^k) =
      ∑ T ∈ (univ : Finset (Fin k)).powerset,
        ordered (ringExpect p) A (fun _ => Y) T * ringExpect p (Y^(k-T.card)) := by
  let F := fun _ : Fin k => Y
  have he := reconstruct (m := fun T => ringExpect p (word F T))
    (by rw [word_empty,ringExpect_unit]) (fun T => ringExpect p (A * word F T)) univ
  change (∑ T ∈ (univ : Finset (Fin k)).powerset,
    ordered (ringExpect p) A F T * ringExpect p (word F (univ \ T))) =
      ringExpect p (A * word F univ) at he
  simpa only [F,word_const,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin] using he.symm

theorem ring_moment_bound (hn : 0 < n) (h : RingFamily p R B A X) (k : ℕ) :
    ‖ringExpect p ((∑ x ∈ offsets n, X x)^k)‖ ≤
      ringMomentCost p R B k * ((2*n:ℕ):ℝ)^(k/2) := by
  let Y := ∑ x ∈ offsets n, X x
  have hL : (1:ℝ) ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*n by omega)
  have hl := zero_le_one.trans hL
  have hB := (norm_nonneg A).trans h.anchor_bound
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [ringMomentCost,ringExpect_unit]
    | succ k =>
      rw [h.translate,ring_reconstruct p k A Y,norm_mul,Complex.norm_natCast,ringMomentCost]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) hl).trans ?_
      rw [Finset.mul_sum,Finset.sum_mul]
      refine sum_le_sum fun T _ => ?_
      have hc := ringCumulantCost_nonneg p hB R T.card
      have hm := ringMomentCost_nonneg p hB R (k-T.card)
      rcases T.eq_empty_or_nonempty with ht|ht
      · subst T
        have hz : ordered (ringExpect p) A (fun _ : Fin k => Y) ∅ = 0 := by
          rw [ordered_step]
          simp [ssubsets,h.centered]
        rw [hz,zero_mul,norm_zero,mul_zero]
        exact mul_nonneg (mul_nonneg hc hm) (pow_nonneg hl _)
      have hT := card_pos.mpr ht
      have hTk : T.card ≤ k := by simpa using card_le_univ T
      have he : (k-T.card)/2+1 ≤ (k+1)/2 := by omega
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (ring_ordered_sum p hn h T)
        (ih (k-T.card) (by omega)) (norm_nonneg _) hc) hl).trans ?_
      refine (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hL he) (mul_nonneg hc hm)))
      rw [pow_succ]
      ring

def ringSixthCost (R : ℕ) (B : ℝ) := ringMomentCost p R B 6

theorem ringSixthCost_nonneg (hB : 0 ≤ B) (R : ℕ) : 0 ≤ ringSixthCost p R B :=
  ringMomentCost_nonneg p hB R 6

theorem ring_sixth_bound (hn : 0 < n) (h : RingFamily p R B A X) :
    ‖ringExpect p ((∑ x ∈ offsets n, X x)^6)‖ ≤
      ringSixthCost p R B * ((2*n:ℕ):ℝ)^3 :=
  ring_moment_bound p hn h 6

end Hubbard.Line
