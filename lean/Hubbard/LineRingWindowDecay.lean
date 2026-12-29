module

public import Hubbard.LineRingWindowCompare

/-!
# Uniform spatial decay up to linear times

For the central part use radius floor(n/8). Outside the ring keep another
floor(|x|/4) sites. This leaves exponential decay in the ring length and
an independent summable factor in the displacement.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Fin.CommRing Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingWindow
open Fock CARTrace Thermal ExpLocality

variable (p : Model) (q : Channel) {n r : ℕ} {x : ℤ} {t : ℝ}

def speed := 512 * (1 + Real.exp 1)

theorem one_le_speed : 1 ≤ speed := by
  unfold speed
  linarith [Real.exp_pos 1]

def exponent := min (1/2) (min (-Real.log (rate p)) (-Real.log (seamRate p)))

theorem exponent_pos : 0 < exponent p :=
  lt_min (by norm_num)
    (lt_min (neg_pos.mpr (Real.log_neg (rate_pos p) (rate_lt_one p)))
      (neg_pos.mpr (Real.log_neg (seamRate_pos p) (seamRate_lt_one p))))

def decay := exponent p / 32

theorem decay_pos : 0 < decay p := div_pos (exponent_pos p) (by norm_num)

theorem speed_bounds (hw : speed * (1+|t|) ≤ ((2*n:ℕ):ℝ)) :
    8 ≤ n ∧ |t| ≤ ((2*n:ℕ):ℝ) ∧ 8 * Real.exp 1 * |t| ≤ (n:ℝ)/32 := by
  have h := mul_nonneg (Real.exp_pos 1).le (abs_nonneg t)
  have ht := abs_nonneg t
  have he := Real.exp_pos 1
  unfold speed at hw
  push_cast at hw ⊢
  refine ⟨?_,by linarith,by linarith⟩
  exact_mod_cast (by linarith : (8:ℝ) ≤ n)

theorem radius_le (hn : 8 ≤ n) : (n:ℝ)/16 ≤ ((n/8:ℕ):ℝ) := by
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<16)]
  exact_mod_cast (by omega : n ≤ (n/8)*16)

theorem tails (h : 8 * Real.exp 1 * |t| ≤ (r:ℝ)/2) :
    light r t ≤ Real.exp (-exponent p * r) ∧
    seamRate p ^ r ≤ Real.exp (-exponent p * r) ∧
    rate p ^ r ≤ Real.exp (-exponent p * r) := by
  have h₁ : exponent p ≤ 1/2 := min_le_left ..
  have h₂ : exponent p ≤ -Real.log (seamRate p) :=
    (min_le_right ..).trans (min_le_right ..)
  have h₃ : exponent p ≤ -Real.log (rate p) :=
    (min_le_right ..).trans (min_le_left ..)
  have hn := Nat.cast_nonneg (α := ℝ) r
  refine ⟨?_,?_,?_⟩
  · rw [light,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h₁ hn]
  · conv_lhs => rw [← Real.exp_log (seamRate_pos p),← Real.exp_nat_mul]
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h₂ hn]
  · conv_lhs => rw [← Real.exp_log (rate_pos p),← Real.exp_nat_mul]
    rw [Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right h₃ hn]

theorem displacement_bound [NeZero n] (hw : speed * (1+|t|) ≤ ((2*n:ℕ):ℝ))
    (hx : x ∈ offsets n) :
    ‖displacement p q n x t - currentCorr p q x t‖ ≤
      48 * Real.exp (-decay p * ((2*n:ℕ):ℝ)) := by
  obtain ⟨hn,_,ht⟩ := speed_bounds hw
  obtain ⟨ha,hb,hc⟩ := tails p (r := n/8) (t := t) (by linarith [radius_le hn])
  have hd : Real.exp (-exponent p * ((n/8:ℕ):ℝ)) ≤
      Real.exp (-decay p * ((2*n:ℕ):ℝ)) := by
    rw [Real.exp_le_exp,decay]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (radius_le hn) (exponent_pos p).le]
  exact (compare p q (r := n/8) (by omega) hx t).trans (by linarith)

theorem outside_bound (hw : speed * (1+|t|) ≤ ((2*n:ℕ):ℝ))
    (hx : x ∉ offsets n) :
    ‖currentCorr p q x t‖ ≤
      12 * Real.exp (-decay p * ((2*n:ℕ):ℝ)) * Real.exp (-decay p * |(x:ℝ)|) := by
  obtain ⟨hn,_,ht⟩ := speed_bounds hw
  rw [mem_offsets] at hx
  have hx' : n ≤ x.natAbs := by omega
  let s := n/8 + x.natAbs/4
  have hs : (n:ℝ)/16 + |(x:ℝ)|/16 ≤ (s:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    unfold s
    rw [Nat.cast_add]
    refine add_le_add (radius_le hn) ?_
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<16)]
    exact_mod_cast (by omega : x.natAbs ≤ x.natAbs/4*16)
  obtain ⟨ha,_,hc⟩ := tails p (r := s) (t := t) (by linarith [abs_nonneg (x:ℝ)])
  have hd : Real.exp (-exponent p * s) ≤ Real.exp (-decay p * ((2*n:ℕ):ℝ)) *
      Real.exp (-decay p * |(x:ℝ)|) := by
    rw [← Real.exp_add,Real.exp_le_exp,decay]
    push_cast
    linarith [mul_le_mul_of_nonneg_left hs (exponent_pos p).le,
      mul_nonneg (exponent_pos p).le (abs_nonneg (x:ℝ))]
  refine (line_tail p q (r := s) (N := s) (x := x) (by unfold s; omega) t).trans ?_
  linarith

end Hubbard.Line.RingWindow
