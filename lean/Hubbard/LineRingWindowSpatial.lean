module

public import Hubbard.LineRingWindowDecay

/-!
# All displacements on one linear time window

The finite sum is extended by zero to the integers. The complement is
bounded by a separately summable weight. Two extra factors of the length
are reserved for the time integration of the current.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Fin.CommRing Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingWindow
open Fock CARTrace Thermal ExpLocality

variable (p : Model) (q : Channel) {n : ℕ} {t : ℝ}

theorem supported_sum {V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    (n : ℕ) (F : ℤ → V) :
    HasSum (fun x => if x ∈ offsets n then F x else 0) (∑ x ∈ offsets n, F x) := by
  have h : ∑ x ∈ offsets n, (if x ∈ offsets n then F x else 0) =
      ∑ x ∈ offsets n, F x := Finset.sum_congr rfl (fun _ hx => ite_eq_left hx)
  rw [← h]
  exact hasSum_sum_of_ne_finset_zero (fun x hx => ite_eq_right hx)

def tailMass := ∑' x : ℤ, Real.exp (-decay p * |(x:ℝ)|)

theorem tailMass_nonneg : 0 ≤ tailMass p := tsum_nonneg (fun _ => (Real.exp_pos _).le)

def cost := (48 + 12 * tailMass p) * (6 / (decay p / 2)^3)

theorem cost_pos : 0 < cost p := by
  have := tailMass_nonneg p
  have := decay_pos p
  unfold cost
  positivity

theorem absorb_cube {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) :
    L^3 * Real.exp (-c * L) ≤ 6/(c/2)^3 * Real.exp (-(c/2) * L) := by
  have h : (c/2*L)^3 / (Nat.factorial 3:ℝ) ≤ Real.exp (c/2*L) :=
    Real.pow_div_factorial_le_exp _ (by positivity) _
  have hh : L^3 ≤ 6/(c/2)^3 * Real.exp (c/2*L) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    rw [mul_pow] at h
    norm_num [Nat.factorial] at h
    linarith
  refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

variable [NeZero n]

theorem spatial_error (hw : speed * (1+|t|) ≤ ((2*n:ℕ):ℝ)) :
    ‖(∑ x ∈ offsets n, displacement p q n x t) - ∑' x : ℤ, currentCorr p q x t‖ ≤
      (48 + 12 * tailMass p) * ((2*n:ℕ):ℝ) * Real.exp (-decay p * ((2*n:ℕ):ℝ)) := by
  let E := Real.exp (-decay p * ((2*n:ℕ):ℝ))
  have hE : 0 < E := Real.exp_pos _
  have h := (supported_sum n (fun x => displacement p q n x t)).sub
    (summable_currentCorr p q t).hasSum
  have hb := (supported_sum n (fun _ => 48 * E)).add
    ((summable_exp_int (decay_pos p)).hasSum.mul_left (12*E))
  refine (h.norm_le_of_bounded hb ?_).trans ?_
  · intro x
    by_cases hx : x ∈ offsets n
    · rw [ite_eq_left hx,ite_eq_left hx]
      exact (displacement_bound p q hw hx).trans (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hx,ite_eq_right hx,zero_add,zero_sub,norm_neg]
      exact outside_bound p q hw hx
  · rw [Finset.sum_const,card_offsets,nsmul_eq_mul]
    have hL : 1 ≤ ((2*n:ℕ):ℝ) := by
      have hn := (speed_bounds hw).1
      exact_mod_cast (by omega : 1 ≤ 2*n)
    have ht := le_mul_of_one_le_right
      (mul_nonneg (by positivity : 0 ≤ 12*E) (tailMass_nonneg p)) hL
    change ((2*n:ℕ):ℝ) * (48*E) + 12*E*tailMass p ≤
      (48+12*tailMass p)*((2*n:ℕ):ℝ)*E
    linarith

theorem spatial_weighted (hw : speed * (1+|t|) ≤ ((2*n:ℕ):ℝ)) :
    ((2*n:ℕ):ℝ)^2 *
      ‖(∑ x ∈ offsets n, displacement p q n x t) - ∑' x : ℤ, currentCorr p q x t‖ ≤
      cost p * Real.exp (-(decay p / 2) * ((2*n:ℕ):ℝ)) := by
  refine (mul_le_mul_of_nonneg_left (spatial_error p q hw) (sq_nonneg _)).trans ?_
  have h := mul_le_mul_of_nonneg_left
    (absorb_cube (decay_pos p) (Nat.cast_nonneg (α := ℝ) (2*n)))
    (show 0 ≤ 48 + 12*tailMass p by have := tailMass_nonneg p; positivity)
  unfold cost
  linarith

theorem spatial_exponential (hw : speed * (1+|t|) ≤ ((2*n:ℕ):ℝ)) :
    ‖(∑ x ∈ offsets n, displacement p q n x t) - ∑' x : ℤ, currentCorr p q x t‖ ≤
      cost p * Real.exp (-(decay p / 2) * ((2*n:ℕ):ℝ)) := by
  have hL : 1 ≤ ((2*n:ℕ):ℝ) := by
    have hn := (speed_bounds hw).1
    exact_mod_cast (by omega : 1 ≤ 2*n)
  exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := 2) hL)).trans (spatial_weighted p q hw)

end Hubbard.Line.RingWindow
