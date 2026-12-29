module

public import Hubbard.RingTripleLimitFar

/-!
# Summable majorant for the finite-ring comparison error

Extend the finite sum by zero. A common geometric rate accounts for
the near-region seam error, the ordered cumulant in the far region,
and the two tails of the line sum.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.RingTripleLimit
open RingWindow

variable (p : Model)

def ratio : ℝ :=
  Real.exp (max (Real.log (seamRate p)) (Real.log (bandRate p)) / 128)

theorem ratio_pos : 0 < ratio p := Real.exp_pos _

theorem ratio_lt : ratio p < 1 := by
  rw [ratio, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (max_lt (Real.log_neg (seamRate_pos p) (seamRate_lt_one p))
    (Real.log_neg (bandRate_pos p) (bandRate_lt_one p))) (by norm_num)

private theorem rates :
    seamRate p ≤ ratio p ^ 128 ∧ bandRate p ≤ ratio p ^ 128 ∧ rate p ≤ ratio p ^ 128 := by
  have h : ratio p ^ 128 = Real.exp (max (Real.log (seamRate p)) (Real.log (bandRate p))) := by
    rw [ratio, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hs : seamRate p ≤ ratio p ^ 128 := by
    rw [h, ← Real.log_le_log_iff (seamRate_pos p) (Real.exp_pos _), Real.log_exp]
    exact le_max_left ..
  have hb : bandRate p ≤ ratio p ^ 128 := by
    rw [h, ← Real.log_le_log_iff (bandRate_pos p) (Real.exp_pos _), Real.log_exp]
    exact le_max_right ..
  refine ⟨hs, hb, le_trans ?_ hb⟩
  have he := rate_le_bandRate p 1
  rw [pow_one] at he
  exact he.trans ((pow_le_pow_of_le_one (bandRate_pos p).le (bandRate_lt_one p).le
    (show 1 ≤ 192 * 1 by decide)).trans_eq (pow_one _))

private theorem scale_power {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ ratio p ^ 128)
    {k t : ℕ} (ht : t ≤ 128*k) : a^k ≤ ratio p ^ t := by
  refine (pow_le_pow_left₀ ha hb k).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (ratio_pos p).le (ratio_lt p).le ht

def ringCost := 4 * Cumulant.cost 2 / (ratio p ^ 128)

def errorCost := 20 + (ringCost p + 8 / rate p)

theorem ringCost_nonneg : 0 ≤ ringCost p := by
  have := Cumulant.cost_nonneg 2
  have := ratio_pos p
  unfold ringCost
  positivity

theorem errorCost_pos : 0 < errorCost p := by
  have := ringCost_nonneg p
  have := rate_pos p
  unfold errorCost
  positivity

variable (a b : Axis) {n d : ℕ} {x : ℤ}

private theorem line_far (hh : p.h = 0) (h : n/4 < d+1 ∨ n/4 < x.natAbs) :
    ‖lineTerm p a b (d+1) x‖ ≤ 8 / rate p * ratio p ^ (n+d+x.natAbs) := by
  have hε : ‖epsilonXY a b / 2‖ ≤ 1 := by
    cases a <;> cases b <;> norm_num [epsilonXY]
  rw [lineTerm, triple_eq_probeLimit p hh a b d x, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hε).trans
    ((probeLimit_tail p (d+1) (-x)).trans ?_)
  rw [Int.natAbs_neg, ← pow_add, mul_comm]
  exact mul_le_mul_of_nonneg_left (scale_power p (bandRate_pos p).le (rates p).2.1 (by omega))
    (div_nonneg (by norm_num) (rate_pos p).le)

variable [NeZero n]

private theorem ring_far (hh : p.h = 0) (hn : 8 ≤ n) (hd : d+1 < n) (hx : x ∈ offsets n)
    (h : n/4 < d+1 ∨ n/4 < x.natAbs) :
    ‖ringTerm p a b n (d+1) x‖ ≤ ringCost p * ratio p ^ (n+d+x.natAbs) := by
  obtain ⟨s, hs, he⟩ := far p a b hh hn hd hx h
  have hq := ratio_pos p
  refine he.trans ?_
  rw [ringCost, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by norm_num) (Cumulant.cost_nonneg _))
  have h₁ := pow_le_pow_left₀ (seamRate_pos p).le (rates p).1 s
  rw [← pow_mul] at h₁
  refine (mul_le_mul_of_nonneg_right h₁ (pow_nonneg hq.le 128)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_of_le_one hq.le (ratio_lt p).le (by omega)

/-- The first index is the positive separation minus one. -/
def finiteTerm (n : ℕ) [NeZero n] (t : ℕ × ℤ) : ℂ :=
  if t.1 + 1 < n ∧ t.2 ∈ offsets n then ringTerm p a b n (t.1+1) t.2 else 0

theorem comparison (hh : p.h = 0) (hn : 8 ≤ n) (t : ℕ × ℤ) :
    ‖finiteTerm p a b n t - lineTerm p a b (t.1+1) t.2‖ ≤
      errorCost p * ratio p ^ (n+t.1+t.2.natAbs) := by
  obtain ⟨d,x⟩ := t
  dsimp only [finiteTerm]
  have hq := ratio_pos p
  have hR := ringCost_nonneg p
  have hP := rate_pos p
  by_cases h : n/4 < d+1 ∨ n/4 < x.natAbs
  · have h₁ :
        ‖if d+1 < n ∧ x ∈ offsets n then ringTerm p a b n (d+1) x else 0‖ ≤
          ringCost p * ratio p ^ (n+d+x.natAbs) := by
      split
      · next hi => exact ring_far p a b hh hn hi.1 hi.2 h
      · rw [norm_zero]; positivity
    refine (norm_sub_le _ _).trans ((add_le_add h₁ (line_far p a b hh h)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)
  · have hx : x ∈ offsets n := mem_offsets.mpr (by omega)
    rw [ite_eq_left (show d+1 < n ∧ x ∈ offsets n from ⟨by omega,hx⟩)]
    refine (near p a b (m := n/4) (by omega) (by omega) (by omega)).trans ?_
    have ht : n+d+x.natAbs ≤ 128*(n/4) := by omega
    have h₁ := scale_power p (seamRate_pos p).le (rates p).1 ht
    have h₂ := scale_power p hP.le (rates p).2.2 ht
    have h₃ : 20 ≤ errorCost p := le_add_of_nonneg_right (by positivity)
    exact le_trans (by linarith) (mul_le_mul_of_nonneg_right h₃ (pow_nonneg hq.le _))

end Hubbard.Line.RingTripleLimit
