module

public import Hubbard.LineCumulant

/-!
# The exponential estimate for ordered cumulants

Uniformly bounded factors of support radius R yield the explicit estimate
exp(C·l·log(l+1) - c·D/l). The constants are independent of the number,
locations and order of the factors.
-/

@[expose] public section
noncomputable section

open Finset Real
namespace Hubbard.Cumulant

theorem cost_exp_le (n : ℕ) :
    cost n ≤ exp (((n+1:ℕ):ℝ) * (log 4 + log (((n+1:ℕ):ℝ)+1))) := by
  rw [exp_nat_mul, exp_add, exp_log (by norm_num : (0:ℝ)<4), exp_log (by positivity)]
  have h : (n.factorial:ℝ) ≤ (n:ℝ) ^ n := by exact_mod_cast n.factorial_le_pow
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 4^n)).trans ?_
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) n).trans
    (pow_le_pow_right₀ (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]) (Nat.le_succ _))

theorem gap_exp_le {q : ℝ} (hq : 0 < q) (hq' : q < 1) (R D l : ℕ) (hl : 0 < l) :
    q ^ (D/l - 2*R) ≤ exp ((2*(R:ℝ)+1) * (-log q) - (-log q) * D / l) := by
  let d := D/l - 2*R
  have hd : D ≤ (d + (2*R+1)) * l := by
    exact ((Nat.div_lt_iff_lt_mul hl).mp (by unfold d; omega)).le
  have hr : (D:ℝ) / l ≤ (d:ℝ) + (2*(R:ℝ)+1) := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<l)]
    exact_mod_cast hd
  have hlog := neg_nonneg.mpr (log_neg hq hq').le
  calc
    _ = exp ((d:ℝ) * log q) := by rw [exp_nat_mul, exp_log hq]
    _ ≤ _ := by
      rw [exp_le_exp, mul_div_assoc]
      linarith [mul_le_mul_of_nonneg_left hr hlog]

/-- The prefactor in the exponent absorbs the integer rounding and the
two support radii, as well as the bound B on each observable. -/
def exponent (q B : ℝ) (R : ℕ) : ℝ :=
  1 + (log 4 + log 2 + log B + (2*(R:ℝ)+1)*(-log q)) / log 2

theorem exponent_pos {q B : ℝ} (hq : 0 < q) (hq' : q < 1) (hB : 1 ≤ B) (R : ℕ) :
    0 < exponent q B R := by
  have hq₁ := neg_pos.mpr (log_neg hq hq')
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have h₄ := log_pos (by norm_num : (1:ℝ)<4)
  have hB' := log_nonneg hB
  unfold exponent
  positivity

theorem growth_exp_le {q B : ℝ} (hq : 0 < q) (hq' : q < 1) (hB : 1 ≤ B)
    (R D n : ℕ) :
    cost n * ((2 * q ^ (D/(n+1)-2*R)) * B ^ (n+1)) ≤
      exp (exponent q B R * (n+1:ℕ) * log (((n+1:ℕ):ℝ)+1) -
        (-log q) * D / (n+1:ℕ)) := by
  let l := n+1
  have hl : 0 < l := Nat.succ_pos _
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hq₁ := neg_pos.mpr (log_neg hq hq')
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have h₄ := log_pos (by norm_num : (1:ℝ)<4)
  have hB' := log_nonneg hB
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  let A := log 4 + log 2 + log B + (2*(R:ℝ)+1)*(-log q)
  have hA : 0 ≤ A := by unfold A; positivity
  have hlog : log 2 ≤ log ((l:ℝ)+1) := log_le_log (by norm_num) (by linarith)
  have hbound : (l:ℝ)*A ≤ (l:ℝ) * (A/log 2 * log ((l:ℝ)+1)) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (div_mul_cancel₀ A h₂.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left hlog (by positivity))
  have hp : log 2 + (2*(R:ℝ)+1)*(-log q) ≤
      (l:ℝ) * (log 2 + (2*(R:ℝ)+1)*(-log q)) :=
    le_mul_of_one_le_left (by positivity) hl'
  have he : B ^ l = exp ((l:ℝ)*log B) := by rw [exp_nat_mul, exp_log hB₀]
  refine (mul_le_mul (cost_exp_le n)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (gap_exp_le hq hq' R D l hl) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ B ^ l)) (by positivity) (exp_pos _).le).trans ?_
  rw [he, show (2:ℝ) * exp ((2*(R:ℝ)+1) * (-log q) - (-log q) * D / l) =
      exp (log 2 + ((2*(R:ℝ)+1) * (-log q) - (-log q) * D / l)) by
        rw [exp_add,exp_log (by norm_num : (0:ℝ)<2)], ← exp_add, ← exp_add, exp_le_exp]
  change (l:ℝ) * (log 4 + log ((l:ℝ)+1)) + _ ≤
    (1+A/log 2) * l * log ((l:ℝ)+1) - (-log q)*D/l
  unfold A at *
  linarith

end Hubbard.Cumulant

namespace Hubbard.Line
open CARTrace Cumulant

variable {ι : Type*} [LinearOrder ι] {a : ChainAlg} {X : ι → ChainAlg} {S : Finset ι}
  {R : ℕ} {x : ℤ} {c : ι → ℤ} (p : Model)

theorem ordered_exponential (ha : a ∈ alg annihilate (around x R))
    (hx : ∀ i ∈ S, X i ∈ alg annihilate (around (c i) R))
    (hc : CommutesAway X c S R) {u v : ℤ}
    (hu : u ∈ insert x (S.image c)) (hv : v ∈ insert x (S.image c))
    {B : ℝ} (hB : 1 ≤ B) (ha' : ‖a‖ ≤ B) (hx' : ∀ i ∈ S, ‖X i‖ ≤ B) :
    ‖ordered (state p) a X S‖ ≤
      exp (exponent (rate p) B R * (S.card+1:ℕ) * log (((S.card+1:ℕ):ℝ)+1) -
        (-log (rate p)) * (v-u).toNat / (S.card+1:ℕ)) := by
  have hp := rate_pos p
  have hB₀ := zero_lt_one.trans_le hB
  refine (ordered_diameter p ha hx hc hu hv).trans (le_trans ?_
    (growth_exp_le hp (rate_lt_one p) hB R (v-u).toNat S.card))
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (cost_nonneg _)
  rw [pow_succ', ← prod_const]
  exact mul_le_mul ha' (prod_le_prod₀ (fun i _ => norm_nonneg _) hx')
    (prod_nonneg fun _ _ => norm_nonneg _) hB₀.le

end Hubbard.Line