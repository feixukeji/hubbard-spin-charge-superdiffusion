module

public import Hubbard.RingGaussianSpin
public import Hubbard.LineRingWindowSpatial
public import Hubbard.LineTotalCorrelation
public import Hubbard.LineBulkDensity

/-!
# From periodic magnetization to the infinite susceptibility

The variance on the actual periodic Hubbard Fock space is compared
with the bulk susceptibility in the infinite Gibbs state. The estimate
uses a periodic seam comparison near the origin and clustering outside.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.Gaussian
open Fock CARTrace RingWindow

variable (p : Model) {n r : ℕ} {x : ℤ}

theorem pair_hasSum :
    HasSum (densityPair p .spin) (susceptibility p .spin : ℂ) := by
  unfold densityPair
  simpa only [flow_zero] using densityCov_sum p .spin 0

theorem pair_outside (hx : x ∉ offsets n) :
    ‖densityPair p .spin x‖ ≤
      12 * Real.exp (-decay p * ((2*n:ℕ):ℝ)) * Real.exp (-decay p * |(x:ℝ)|) := by
  rw [mem_offsets] at hx
  have hx' : n ≤ x.natAbs := by omega
  have he : (n:ℝ) ≤ (x.natAbs:ℝ) := by exact_mod_cast hx'
  have ht := (tails p (r := x.natAbs) (t := 0) (by simp; positivity)).2.2
  have hd : Real.exp (-exponent p * x.natAbs) ≤
      Real.exp (-decay p * ((2*n:ℕ):ℝ)) * Real.exp (-decay p * |(x:ℝ)|) := by
    rw [← Real.exp_add,Real.exp_le_exp,decay,← Int.cast_abs,← Int.natCast_natAbs,
      Int.cast_natCast]
    push_cast
    linarith [mul_le_mul_of_nonneg_left he (exponent_pos p).le,
      mul_nonneg (exponent_pos p).le (Nat.cast_nonneg (α := ℝ) x.natAbs)]
  refine (densityPair_bound p .spin x).trans ?_
  linarith [Real.exp_pos (-exponent p * x.natAbs)]

variable [NeZero n]

theorem pair_near (hh : p.h = 0) (hn : r+r+1 ≤ n) (hx : x ∈ offsets n) (hr : x.natAbs ≤ r) :
    ‖ringExpect p (spinAt n 0 * spinAt n x) - densityPair p .spin x‖ ≤
      8 * seamRate p ^ r + 32 * rate p ^ r := by
  have h₁ := densityAt_localAt .spin 0 (show (0:ℤ).natAbs ≤ r by simp)
  have h₂ := densityAt_localAt .spin x hr
  have h := (h₁.mul h₂).ring_error_even p (n := n) (N := r) hn
  have hx₀ : (0:ℤ) ∈ offsets n := mem_offsets.mpr (by omega)
  have ha : evenRead ((densityAt .spin 0 * densityAt .spin x) n) =
      spinAt n 0 * spinAt n x := evenRead_eq ((spinAt_match hx₀).mul (spinAt_match hx))
  have hb : ‖(densityAt .spin 0 * densityAt .spin x) r‖ ≤ 2 * 2 :=
    norm_mul_le_of_le (norm_dens r .spin 0) (norm_dens r .spin x)
  rw [ha] at h
  rw [ringExpect,densityPair,chainCov,state_spin_zero p hh 0,zero_mul,sub_zero,densityOp,
    densityOp,← ofQuasi_mul,state_ofQuasi]
  exact h.trans (add_le_add
    (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (seamRate_pos p).le _))
    (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (rate_pos p).le _)))

theorem pair_far (hh : p.h = 0) (hx : x ∈ offsets n) (hr : r ≤ x.natAbs) :
    ‖ringExpect p (spinAt n 0 * spinAt n x) - densityPair p .spin x‖ ≤
      8 * seamRate p ^ r + 8 * rate p ^ r := by
  have ha := ring_cluster_even p (r := 0) (N := r) (NeZero.pos n)
    (evenAlg_le (spinAt_zero_mem n))
    (evenAlg_le (spinAt_mem (T := {i : ℤ | 0+r ≤ i.natAbs}) hx (by simpa using hr)))
  have hm : ringExpect p (spinAt n 0) = 0 := spin_zero p hh _
  rw [ringCov,hm,zero_mul,sub_zero] at ha
  refine (norm_sub_le ..).trans (add_le_add (ha.trans ?_) ((densityPair_bound p .spin x).trans ?_))
  · rw [mul_comm (8:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (seamRate_pos p).le r)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (spinAt_norm n 0) (by norm_num))
      (spinAt_norm n x) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (rate_pos p).le (rate_lt_one p).le hr) (by norm_num)

theorem pair_inside (hh : p.h = 0) (hn : 8 ≤ n) (hx : x ∈ offsets n) :
    ‖ringExpect p (spinAt n 0 * spinAt n x) - densityPair p .spin x‖ ≤
      48 * Real.exp (-decay p * ((2*n:ℕ):ℝ)) := by
  obtain ⟨_,hb,hc⟩ := tails p (r := n/8) (t := 0) (by simp; positivity)
  have hd : Real.exp (-exponent p * ((n/8:ℕ):ℝ)) ≤
      Real.exp (-decay p * ((2*n:ℕ):ℝ)) := by
    rw [Real.exp_le_exp,decay]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (radius_le hn) (exponent_pos p).le]
  have hp := Real.exp_pos (-decay p * ((2*n:ℕ):ℝ))
  rcases le_total x.natAbs (n/8) with hr|hr
  · exact (pair_near p hh (by omega) hx hr).trans (by linarith)
  · exact (pair_far p hh hx hr).trans (by linarith)

def row (p : Model) (n : ℕ) [NeZero n] :=
  ∑ x ∈ offsets n, ringExpect p (spinAt n 0 * spinAt n x)

theorem row_error (hh : p.h = 0) (hn : 8 ≤ n) :
    ‖row p n - (susceptibility p .spin : ℂ)‖ ≤
      (48 + 12 * tailMass p) * ((2*n:ℕ):ℝ) * Real.exp (-decay p * ((2*n:ℕ):ℝ)) := by
  let E := Real.exp (-decay p * ((2*n:ℕ):ℝ))
  have hE : 0 < E := Real.exp_pos _
  have h := (supported_sum n (fun x => ringExpect p (spinAt n 0 * spinAt n x))).sub
    (pair_hasSum p)
  have hb := (supported_sum n (fun _ => 48 * E)).add
    ((summable_exp_int (decay_pos p)).hasSum.mul_left (12*E))
  refine (h.norm_le_of_bounded hb ?_).trans ?_
  · intro x
    by_cases hx : x ∈ offsets n
    · rw [ite_eq_left hx,ite_eq_left hx]
      exact (pair_inside p hh hn hx).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hx,ite_eq_right hx,zero_add,zero_sub,norm_neg]
      exact pair_outside p hx
  · rw [Finset.sum_const,card_offsets,nsmul_eq_mul]
    have hL : 1 ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*n)
    have ht := le_mul_of_one_le_right
      (mul_nonneg (by positivity : 0 ≤ 12*E) (tailMass_nonneg p)) hL
    change ((2*n:ℕ):ℝ) * (48*E) + 12*E*tailMass p ≤
      (48+12*tailMass p)*((2*n:ℕ):ℝ)*E
    linarith

theorem variance_eq (hh : p.h = 0) (n : ℕ) [NeZero n] :
    ringExpect p (totalSpin (2*n)^2) = ((2*n:ℕ):ℂ) * row p n := by
  have h := (spin_family p hh n).translate 1
  rw [pow_one,Finset.mul_sum,ringExpect_finsetSum,spin_sum] at h
  exact h

theorem variance_exponential (hh : p.h = 0) (hn : 8 ≤ n) :
    ‖ringExpect p (totalSpin (2*n)^2) - ((2*n:ℕ):ℂ) * (susceptibility p .spin:ℂ)‖ ≤
      cost p * Real.exp (-(decay p / 2) * ((2*n:ℕ):ℝ)) := by
  have hL : 1 ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*n)
  rw [variance_eq p hh,← mul_sub,norm_mul,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (row_error p hh hn) (zero_le_one.trans hL)).trans ?_
  refine (le_mul_of_one_le_left (by have := tailMass_nonneg p; positivity) hL).trans ?_
  have h := mul_le_mul_of_nonneg_left
    (absorb_cube (decay_pos p) (Nat.cast_nonneg (α := ℝ) (2*n)))
    (show 0 ≤ 48 + 12*tailMass p by have := tailMass_nonneg p; positivity)
  unfold cost
  linarith

theorem variance_error (hh : p.h = 0) (hn : 8 ≤ n) :
    ‖ringExpect p (totalSpin (2*n)^2) - ((2*n:ℕ):ℂ) * (susceptibility p .spin:ℂ)‖ ≤ cost p := by
  refine (variance_exponential p hh hn).trans (mul_le_of_le_one_right (cost_pos p).le ?_)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (half_pos (decay_pos p)).le) (Nat.cast_nonneg _))

end Hubbard.Line.Gaussian
