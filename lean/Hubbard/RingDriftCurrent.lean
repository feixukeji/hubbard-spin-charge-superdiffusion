module

public import Hubbard.RingTripleLimit
public import Hubbard.RingReflection
public import Hubbard.LineInsertion

/-!
# Pairing the ring current with the local insertion

Longitudinal spin conservation annihilates both transverse pairings.
The longitudinal pairing is the full complex equal-time displacement
sum. Its large-ring estimate uses the real-time window at time zero,
while a direct norm bound covers the remaining lengths.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingDrift
open Fock RingWindow Finset
open RingTripleLimit (S index)
open Insertion (axes)
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Model) {n : ℕ} [NeZero n]

def j {L : ℕ} [NeZero L] (a : Axis) (i : Fin L) :=
  AuxPhysical.j annihilator i (i+1) (index a)

theorem j_z {L : ℕ} [NeZero L] (i : Fin L) :
    j .z i = current annihilator .spin i (i+1) := AuxPhysical.j_z annihilator i (i+1)

theorem onsite (n : ℕ) [NeZero n] :
    ringExpect p (total .spin n *
      (∑ a ∈ axes, S a (0 : Fin (2*n)) * S a (0 : Fin (2*n)))) = 0 := by
  rw [Finset.mul_sum, ringExpect_finsetSum]
  refine sum_eq_zero fun a _ => ?_
  rw [← mul_assoc]
  have h := RingReflection.total_spin_pair p (n := n) 0 0 (index a) (index a)
  rw [RingReflection.reflect_center] at h
  exact neg_eq_self.mp h.symm

private def Z (n : ℕ) := AuxPhysical.M (annihilator (L := 2*n)) univ 2

omit [NeZero n] in
private theorem Z_commutes (n : ℕ) : Commute (ringH p (2*n)) (Z n) := by
  rw [commute_iff_lie_eq, Z, AuxPhysical.M, Finset.sum_apply]
  exact (smul_eq_zero.mp ((car_chain (2*n)).total_conservation .spin
    (Chain.ringBonds (2*n)) p.U p.μ p.h)).resolve_left Complex.I_ne_zero

omit [NeZero n] in
private theorem Z_total (n : ℕ) : ⁅Z n, total .spin n⁆ = 0 := by
  rw [total, lie_sum]
  refine sum_eq_zero fun e _ => ?_
  have h := AuxPhysical.M_rotates_j (car_chain (2*n)) (mem_univ e.1) (mem_univ e.2) 2 2
  rw [current, ← AuxPhysical.j_z]
  refine h.trans ?_
  simp [AuxSplit.nextAxis, AuxSplit.prevAxis]

private theorem current_rotation (a : Axis) :
    ⁅Z n, j a (0 : Fin (2*n))⁆ = Complex.I •
      (if index a = 0 then j .y (0 : Fin (2*n))
       else if index a = 1 then -j .x (0 : Fin (2*n)) else 0) := by
  have h := AuxPhysical.M_rotates_j (car_chain (2*n)) (mem_univ 0)
    (mem_univ (0+1)) 2 (index a)
  exact h

theorem transverse_zero (a : Axis) (ha : a ≠ .z) :
    ringExpect p (total .spin n * j a 0) = 0 := by
  have he (b : Axis) := gibbs_lie_of_commute (Z_commutes p n) p.β (total .spin n * j b 0)
  simp_rw [Yangian.lie_product, Z_total, zero_mul, zero_add, current_rotation] at he
  have h (X : Chain.Space (2*n)) :
      Thermal.gibbs p.β (ringH p (2*n)) (total .spin n * (Complex.I • X)) =
        Complex.I * ringExpect p (total .spin n * X) := by
    simp only [mul_smul_comm, ringExpect, Thermal.gibbs, Matrix.trace_smul,
      smul_eq_mul, mul_div_assoc]
  cases a with
  | x =>
    have hx := he .y
    simp only [index, one_ne_zero, ite_false, ite_true, h,
      mul_eq_zero, Complex.I_ne_zero, false_or] at hx
    simpa [ringExpect, Thermal.gibbs] using hx
  | y =>
    have hy := he .x
    simp only [index, ite_true, h, mul_eq_zero, Complex.I_ne_zero, false_or] at hy
    exact hy
  | z => exact False.elim (ha rfl)

private theorem current_shift (i : Fin (2*n)) :
    ringShift i (j .z 0) = current annihilator .spin i (i+1) := by
  rw [j_z]
  simp only [current, spinCurrent, flux, hop, map_sub, map_smul, map_mul, map_star,
    ringShift_annihilator, zero_add, add_comm 1 i]

/-- Translation of the second current gives the complex correlation per site. -/
theorem longitudinal_sum :
    ringExpect p (total .spin n * j .z 0) =
      ∑ x ∈ offsets n, displacement p .spin n x 0 := by
  have ht (i : Fin (2*n)) :
      ringExpect p (total .spin n * current annihilator .spin i (i+1)) =
        ringExpect p (total .spin n * j .z 0) := by
    rw [← ringShift_expect p i (total .spin n * j .z 0), map_mul, shift_total, current_shift]
  have he : ringExpect p (total .spin n * total .spin n) =
      ((2*n : ℕ) : ℂ) * ringExpect p (total .spin n * j .z 0) := by
    have hj : total .spin n = ∑ i : Fin (2*n), current annihilator .spin i (i+1) :=
      sum_ringBonds (fun e => current annihilator .spin e.1 e.2)
    calc
      _ = ringExpect p (total .spin n * ∑ i : Fin (2*n), current annihilator .spin i (i+1)) :=
        congrArg (fun X => ringExpect p (total .spin n * X)) hj
      _ = _ := by
        simp only [Finset.mul_sum, ringExpect_finsetSum, ht, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]
  have hc := total_corr p .spin (n := n) 0
  rw [Thermal.corr, Thermal.evolve_zero] at hc
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne (2*n)) : ((2*n : ℕ) : ℂ) ≠ 0)
    (he.symm.trans hc)

private theorem line_sum :
    (∑' x : ℤ, currentCorr p .spin x 0) = (totalCorr p .spin 0 : ℂ) := by
  have hi := lineCurrent_inner p .spin 0 0
  rw [sub_zero] at hi
  rw [← hi, inner_self_eq_norm_sq_to_K, ← lineCurrent_norm_sq p .spin 0, Complex.ofReal_pow]
  rfl

private theorem total_bound (n : ℕ) [NeZero n] : ‖total .spin n‖ ≤ ((2*n : ℕ) : ℝ) * 2 := by
  rw [total_eq]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ =>
    show ‖RingWindow.bond .spin n x‖ ≤ 2 from norm_ringCurrent .spin _ _).trans_eq ?_)
  rw [sum_const, card_offsets, nsmul_eq_mul]

def currentCost := RingWindow.cost p +
  (speed * 2 * 2 + ‖(totalCorr p .spin 0 : ℂ)‖) * speed

theorem currentCost_pos : 0 < currentCost p := by
  have := RingWindow.cost_pos p
  have hs : 0 < speed := zero_lt_one.trans_le one_le_speed
  unfold currentCost
  positivity

theorem longitudinal_bound (hn : 8 ≤ n) :
    ‖ringExpect p (total .spin n * j .z 0) - (totalCorr p .spin 0 : ℂ)‖ ≤
      currentCost p / ((2*n : ℕ) : ℝ) := by
  let L : ℝ := ((2*n : ℕ) : ℝ)
  have hL : 1 ≤ L := by unfold L; exact_mod_cast (by omega : 1 ≤ 2*n)
  have hp := zero_lt_one.trans_le hL
  have hs := zero_lt_one.trans_le one_le_speed
  rw [le_div_iff₀ hp]
  by_cases hw : speed ≤ L
  · rw [longitudinal_sum, ← line_sum]
    have he := spatial_weighted p .spin (n := n) (t := 0) (by simpa [L] using hw)
    have hd := decay_pos p
    have hsmall : Real.exp (-(decay p/2)*L) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right (show L ≤ L^2 from by nlinarith)
      (norm_nonneg _)).trans (he.trans ?_)
    exact (mul_le_of_le_one_right (RingWindow.cost_pos p).le hsmall).trans
      (le_add_of_nonneg_right (by positivity))
  · have hu : ‖total .spin n‖ ≤ speed * 2 :=
      (total_bound n).trans (mul_le_mul_of_nonneg_right (le_of_not_ge hw) (by norm_num))
    have hj : ‖j .z (0 : Fin (2*n))‖ ≤ 2 := by rw [j_z]; exact norm_ringCurrent _ _ _
    have he := (ringExpect_contract p _).trans (norm_mul_le_of_le hu hj)
    refine le_trans ?_ (le_add_of_nonneg_left (RingWindow.cost_pos p).le)
    exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add he le_rfl))
      (le_of_not_ge hw) hp.le (by positivity)

theorem current_bound (hh : p.h = 0) (hn : 8 ≤ n) (a : Axis) :
    ‖ringExpect p (total .spin n * j a 0) -
      ∑' x : ℤ, state p (currentOp .spin x * currentAxis a 0)‖ ≤
        currentCost p / ((2*n : ℕ) : ℝ) := by
  rw [Insertion.current_sum p hh]
  by_cases ha : a = .z
  · subst a
    rw [ite_eq_left rfl]
    exact longitudinal_bound p hn
  · rw [ite_eq_right ha, transverse_zero p a ha, sub_zero, norm_zero]
    exact div_nonneg (currentCost_pos p).le (by positivity)

end Hubbard.Line.RingDrift
