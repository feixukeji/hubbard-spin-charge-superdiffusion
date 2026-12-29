module

public import Hubbard.RingCumulantArc
public import Hubbard.RingCumulantMoment

/-! # Quadratic exponential growth for all centred moment bounds -/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open Real Finset

variable (p : Model) {B : ℝ}

theorem ringCumulantCost_le_span (hB : 0 ≤ B) (R k : ℕ) :
    ringCumulantCost p R B k ≤ ringSpanCost p R B k := by
  have hw (x : ℤ) : 0 ≤ ringWeight p k x := (exp_pos _).le
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (tsum_nonneg hw)
    ((ringWeight_summable p k).tsum_le_tsum ?_ (ringSpanWeight_summable p k)) k)
      (ringPrefactor_nonneg p hB R k)
  intro x
  exact le_mul_of_one_le_left (hw x) (le_add_of_nonneg_right (by positivity))

theorem ringCumulantCost_exp (hB : 0 ≤ B) (R k : ℕ) :
    ringCumulantCost p R B k ≤ exp (spanGrowth p R B * ((k:ℝ)+1)^2) :=
  (ringCumulantCost_le_span p hB R k).trans (ringSpanCost_exp p hB R k)

private theorem exponent_split {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    c*(a+1)^2 + (c+1)*b^2 ≤ (c+1)*(a+b+1)^2 - (a+b) := by
  have hu := mul_nonneg (mul_nonneg hc (show 0 ≤ a+1 by positivity)) hb
  nlinarith [mul_nonneg ha hb]

theorem ringMomentCost_exp (hB : 0 ≤ B) (R k : ℕ) :
    ringMomentCost p R B k ≤ exp ((spanGrowth p R B+1) * (k:ℝ)^2) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [ringMomentCost]
    | succ k =>
      let U := (univ : Finset (Fin k)).powerset
      let c := spanGrowth p R B
      let z := (c+1)*((k:ℝ)+1)^2
      have hc : 0 ≤ c := (spanGrowth_pos p hB R).le
      have hs (T : Finset (Fin k)) (_ : T ∈ U) :
          ringCumulantCost p R B T.card * ringMomentCost p R B (k-T.card) ≤
            exp (z - k) := by
        refine (mul_le_mul (ringCumulantCost_exp p hB R T.card) (ih (k-T.card) (by omega))
          (ringMomentCost_nonneg p hB _ _) (exp_pos _).le).trans ?_
        rw [← exp_add,exp_le_exp]
        have ht : T.card ≤ k := by simpa using card_le_univ T
        have he : (T.card:ℝ) + ((k-T.card:ℕ):ℝ) = (k:ℝ) := by
          exact_mod_cast Nat.add_sub_of_le ht
        have h := exponent_split (Nat.cast_nonneg (α := ℝ) T.card)
          (Nat.cast_nonneg (α := ℝ) (k-T.card)) hc
        rw [he] at h
        exact h
      rw [ringMomentCost,Nat.cast_succ]
      refine (sum_le_sum hs).trans ?_
      rw [sum_const,nsmul_eq_mul,show U.card = 2^k by simp [U],Nat.cast_pow,Nat.cast_ofNat]
      have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) h₂ k)
        (exp_pos _).le).trans_eq ?_
      rw [← exp_nat_mul,mul_one,← exp_add,add_comm (k:ℝ),sub_add_cancel]

end Hubbard.Line
