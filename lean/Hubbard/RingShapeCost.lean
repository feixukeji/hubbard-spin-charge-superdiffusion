module

public import Hubbard.RingOrderedWord
public import Hubbard.RingMonomial
public import Hubbard.RingTestScales

/-!
# Absorbing the ordered-shape and trace expansion costs

The label count contributes a quadratic exponent in the total degree.
After including the physical normalization and trace coefficients, a
single lower bound on the moment-cost parameter works for all degrees
`D ≤ 2*N + 2`, including `N = 0`.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Line Line.RingMarked Real

private lemma self_le_exp (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]

private lemma power_le_exp (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x^k ≤ exp ((k : ℝ) * x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hx (self_le_exp x) k

private lemma add_exp_bound {x y a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q)
    (hx : x ≤ exp (a*q)) (hy : y ≤ exp (b*q)) : x+y ≤ exp ((a+b+1)*q) := by
  have hq₀ := zero_le_one.trans hq
  have hx' : x ≤ exp ((a+b)*q) :=
    hx.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb) hq₀))
  have hy' : y ≤ exp ((a+b)*q) :=
    hy.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha) hq₀))
  have h₂ : 2 ≤ exp q := by linarith [add_one_le_exp q]
  rw [add_mul (a+b), one_mul, exp_add]
  exact (add_le_add hx' hy').trans ((mul_two _).symm.le.trans
    (mul_le_mul_of_nonneg_left h₂ (exp_pos _).le))

private lemma label_bound {k P D : ℕ} (hk : k ≤ D) (hP : P ≤ D) {a : ℝ} (ha : 0 ≤ a) :
    (P : ℝ)^k * (((P : ℝ)+1) * (2 * (P : ℝ) * (P+2)) * a^P) ≤
      exp ((6+a) * ((D : ℝ)+1)^2) := by
  have hp := Nat.cast_nonneg (α := ℝ) P
  have hd := Nat.cast_nonneg (α := ℝ) D
  have hk' : (k : ℝ) ≤ D := Nat.cast_le.mpr hk
  have hP' : (P : ℝ) ≤ D := Nat.cast_le.mpr hP
  have h₁ := add_one_le_exp (P : ℝ)
  have h₂ := self_le_exp (2 * (P : ℝ))
  have h₃ : (P : ℝ)+2 ≤ exp ((P : ℝ)+1) := by linarith [add_one_le_exp ((P : ℝ)+1)]
  refine (mul_le_mul (power_le_exp k hp)
    (mul_le_mul (mul_le_mul h₁ (mul_le_mul h₂ h₃ (by positivity) (exp_pos _).le)
      (by positivity) (exp_pos _).le) (power_le_exp P ha) (by positivity) (by positivity))
    (by positivity) (exp_pos _).le).trans ?_
  simp only [← exp_add, exp_le_exp]
  have hq : 1 ≤ ((D : ℝ)+1)^2 := by nlinarith
  have hu : (P : ℝ) ≤ ((D : ℝ)+1)^2 := by nlinarith
  have hm : (k : ℝ) * P ≤ (D : ℝ)^2 :=
    (mul_le_mul hk' hP' hp hd).trans_eq (sq _).symm
  nlinarith [mul_le_mul_of_nonneg_right hu ha]

variable (p : Model)

/-- Uniform quadratic exponent for the error attached to a single shape. -/
theorem shape_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ k D : ℕ, k ≤ D →
      RingPlace.errorCost p (bound p) k D ≤ Real.exp (C * ((D : ℝ)+1)^2) := by
  have hb := two_le_bound p
  have h₀ : 0 ≤ bound p := by linarith
  have hs := spanGrowth_pos p h₀ 6
  have hc := blockCost_pos p hb
  refine ⟨(spanGrowth p 6 (bound p)+1) + (6+7*blockCost p (bound p)) + 1, by positivity, ?_⟩
  intro k D hk
  rw [RingPlace.errorCost]
  exact add_exp_bound (by positivity) (by positivity) (one_le_pow₀ (by simp))
    (obsCost_mono p h₀ hk) (label_bound hk (Nat.div_le_self D 2) (by positivity))

private lemma total_exponent {N D : ℕ} {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hd : D ≤ 2*N+2) :
    2*(N : ℝ)^2 + (D : ℝ)*t + a*((D : ℝ)+1)^2 ≤
      (2+2*t+9*a) * ((N : ℝ)+1)^2 := by
  have hn := Nat.cast_nonneg (α := ℝ) N
  have hD := Nat.cast_nonneg (α := ℝ) D
  have hd' : (D : ℝ) ≤ 2*(N : ℝ)+2 := by exact_mod_cast hd
  have h₁ : (D : ℝ) ≤ 2*((N : ℝ)+1)^2 := by nlinarith
  have h₂ : ((D : ℝ)+1)^2 ≤ 9*((N : ℝ)+1)^2 := by
    have h := pow_le_pow_left₀ (by positivity : 0 ≤ (D : ℝ)+1)
      (show (D : ℝ)+1 ≤ 3*((N : ℝ)+1) by linarith) 2
    nlinarith
  linarith [mul_le_mul_of_nonneg_right h₁ ht, mul_le_mul_of_nonneg_left h₂ ha]

/-- The full trace shape cost is absorbed uniformly for every larger
choice of the moment-cost parameter. -/
theorem total_shape_cost (C : ℝ) (hC : 0 ≤ C) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C' : ℝ, C₀ ≤ C' → ∀ N D : ℕ, D ≤ 2*N+2 →
      Real.exp (2*(N : ℝ)^2) * ‖χfactor p‖^D *
        (32 * (400 : ℝ)^D * obsCost p (bound p) D + 400^D * Real.exp (C*((D : ℝ)+1)^2)) ≤
        RingTest.momentCost C' N := by
  let s := spanGrowth p 6 (bound p) + 1
  let a := (32+s) + C + 1
  let t := ‖χfactor p‖ * 400
  have hs : 0 < s := add_pos (spanGrowth_pos p (by linarith [two_le_bound p]) 6) zero_lt_one
  have ha : 0 ≤ a := by unfold a; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨2+2*t+9*a, by positivity, ?_⟩
  intro C' hC' N D hd
  have h₂ : 2 ≤ C' := by linarith
  have hq : 1 ≤ ((D : ℝ)+1)^2 := one_le_pow₀ (by simp)
  have hobs : 32 * obsCost p (bound p) D ≤ exp ((32+s)*((D : ℝ)+1)^2) := by
    rw [add_mul, exp_add]
    exact mul_le_mul_of_nonneg_right ((self_le_exp 32).trans
      (exp_le_exp.mpr (le_mul_of_one_le_right (by norm_num) hq))) (obsCost_pos ..).le
  have hsum : 32 * obsCost p (bound p) D + exp (C*((D : ℝ)+1)^2) ≤
      exp (a*((D : ℝ)+1)^2) :=
    add_exp_bound (by positivity) hC hq hobs le_rfl
  calc
    _ = exp (2*(N : ℝ)^2) * t^D *
        (32 * obsCost p (bound p) D + exp (C*((D : ℝ)+1)^2)) := by
      rw [show t = ‖χfactor p‖ * 400 from rfl, mul_pow]
      ring
    _ ≤ exp (2*(N : ℝ)^2) * exp ((D : ℝ)*t) * exp (a*((D : ℝ)+1)^2) := by
      have := obsCost_pos p (bound p) D
      exact mul_le_mul (mul_le_mul_of_nonneg_left (power_le_exp D ht) (exp_pos _).le)
        hsum (by positivity) (by positivity)
    _ ≤ RingTest.momentCost C' N := by
      rw [← exp_add, ← exp_add, RingTest.momentCost, exp_le_exp]
      refine (total_exponent ha ht hd).trans (mul_le_mul hC' ?_ (by positivity) (by linarith))
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by simp) h₂

end Hubbard.RingSeries
