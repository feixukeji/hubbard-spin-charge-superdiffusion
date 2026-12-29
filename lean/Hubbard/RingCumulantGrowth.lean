module

public import Hubbard.RingCumulantSpan
import Mathlib.Analysis.PSeries

/-!
# Uniform growth of the weighted periodic cumulant bounds

After summing all displacements in a block with a distinguished factor,
the constant including one power of the span is at most exponential in
the square of the order. The proof uses the inverse-square series on ℤ.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Real Cumulant

variable (p : Model)

def inverseSquareMass : ℝ := ∑' x : ℤ, 1/(x:ℝ)^2

theorem inverseSquareMass_nonneg : 0 ≤ inverseSquareMass :=
  tsum_nonneg (fun _ => by positivity)

def spanMass := 1 + 18 / (-log (seamRate p))^3 * inverseSquareMass

theorem spanMass_pos : 0 < spanMass p := by
  have := inverseSquareMass_nonneg
  have := neg_pos.mpr (log_neg (seamRate_pos p) (seamRate_lt_one p))
  unfold spanMass
  positivity

theorem ringSpanWeight_compare (k : ℕ) (x : ℤ) :
    ringSpanWeight p k x ≤ (if x = 0 then 1 else 0) +
      (18 / ringExponent p k ^ 3) * (1 / (x:ℝ)^2) := by
  by_cases hx : x = 0
  · subst x
    simp [ringSpanWeight,ringWeight]
  have hy : (1:ℝ) ≤ |(x:ℝ)| := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact_mod_cast (by omega : 1 ≤ x.natAbs)
  have hy' := zero_lt_one.trans_le hy
  have he := ringExponent_pos p k
  have h := Real.pow_div_factorial_le_exp (ringExponent p k * |(x:ℝ)|) (by positivity) 3
  norm_num [Nat.factorial] at h
  rw [ringSpanWeight,ringWeight,neg_mul,exp_neg,ite_eq_right hx,zero_add,← sq_abs (x:ℝ),
    ← div_eq_mul_inv,← div_eq_mul_one_div,div_div]
  rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
  have h' := mul_le_mul_of_nonneg_right (show 1+2*|(x:ℝ)| ≤ 3*|(x:ℝ)| by linarith)
    (show 0 ≤ ringExponent p k ^ 3 * |(x:ℝ)|^2 by positivity)
  linarith

theorem ringSpanWeight_mass (k : ℕ) :
    (∑' x : ℤ, ringSpanWeight p k x) ≤ spanMass p * ((k:ℝ)+1)^6 := by
  have h₀ : HasSum (fun x : ℤ => if x = 0 then (1:ℝ) else 0) 1 := by
    simpa using hasSum_ite_eq (0:ℤ) (1:ℝ)
  have h₁ := (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))).hasSum
  have h := h₀.add (h₁.mul_left (18 / ringExponent p k ^ 3))
  refine (hasSum_le (ringSpanWeight_compare p k) (ringSpanWeight_summable p k).hasSum h).trans ?_
  change 1 + 18 / ringExponent p k ^ 3 * inverseSquareMass ≤ _
  have he : 18 / ringExponent p k ^ 3 =
      18 / (-log (seamRate p))^3 * ((k:ℝ)+1)^6 := by
    rw [ringExponent,div_pow,div_div_eq_mul_div,← pow_mul]
    ring
  rw [he,spanMass,add_mul,one_mul]
  have hk : 1 ≤ ((k:ℝ)+1)^6 := one_le_pow₀ (by simp)
  linarith

theorem ringSpanWeight_exp (k : ℕ) :
    (∑' x : ℤ, ringSpanWeight p k x) ≤ exp (spanMass p + 6*((k:ℝ)+1)) := by
  have hb : spanMass p ≤ exp (spanMass p) := by linarith [add_one_le_exp (spanMass p)]
  have hk : (k:ℝ)+1 ≤ exp ((k:ℝ)+1) := by linarith [add_one_le_exp ((k:ℝ)+1)]
  rw [exp_add,show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,exp_nat_mul]
  exact (ringSpanWeight_mass p k).trans (mul_le_mul hb
    (pow_le_pow_left₀ (by positivity) hk _) (by positivity) (exp_pos _).le)

def spanGrowth (R : ℕ) (B : ℝ) :=
  14 + (2*(R:ℝ)+1)*(-log (seamRate p)) + B + spanMass p

theorem spanGrowth_pos {B : ℝ} (hB : 0 ≤ B) (R : ℕ) : 0 < spanGrowth p R B := by
  have := neg_pos.mpr (log_neg (seamRate_pos p) (seamRate_lt_one p))
  have := spanMass_pos p
  unfold spanGrowth
  positivity

theorem ringSpanCost_exp {B : ℝ} (hB : 0 ≤ B) (R k : ℕ) :
    ringSpanCost p R B k ≤ exp (spanGrowth p R B * ((k:ℝ)+1)^2) := by
  let a := (2*(R:ℝ)+1)*(-log (seamRate p))
  let q := (k:ℝ)+1
  have hk := Nat.cast_nonneg (α := ℝ) k
  have hq : 1 ≤ q := by unfold q; linarith
  have ha : 0 ≤ a := by
    have := neg_pos.mpr (log_neg (seamRate_pos p) (seamRate_lt_one p))
    unfold a
    positivity
  have hc : Cumulant.cost k ≤ exp (q * (4+q)) := by
    refine (cost_exp_le k).trans ?_
    rw [exp_le_exp,Nat.cast_add,Nat.cast_one]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold q
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      log_le_sub_one_of_pos (by positivity : 0 < ((k:ℝ)+1)+1)]
  have hm : 0 ≤ ∑' x : ℤ, ringSpanWeight p k x := by
    apply tsum_nonneg
    intro x
    unfold ringSpanWeight ringWeight
    positivity
  have hb : B ≤ exp B := by linarith [add_one_le_exp B]
  have h₂ : (2:ℝ) ≤ exp 2 := by linarith [add_one_le_exp 2]
  unfold ringSpanCost ringPrefactor
  refine (mul_le_mul (mul_le_mul hc
    (mul_le_mul (mul_le_mul_of_nonneg_right h₂ (exp_pos a).le)
      (pow_le_pow_left₀ hB hb (k+1)) (by positivity) (by positivity)) (by positivity)
        (exp_pos _).le) (pow_le_pow_left₀ hm (ringSpanWeight_exp p k) k)
      (by positivity) (by positivity)).trans ?_
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add,← exp_add,exp_le_exp,
    Nat.cast_add,Nat.cast_one]
  change q * (4+q) + (2+a+q*B) + (k:ℝ)*(spanMass p+6*q) ≤
    (14+a+B+spanMass p)*q^2
  have hu : q ≤ q^2 := by nlinarith
  have hl : 1 ≤ q^2 := hq.trans hu
  have ht := spanMass_pos p
  have he : (k:ℝ) = q-1 := by unfold q; ring
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hl ha,mul_le_mul_of_nonneg_right hu hB,
    mul_le_mul_of_nonneg_right hu ht.le]

end Hubbard.Line
