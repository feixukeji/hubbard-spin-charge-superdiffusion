module

public import Hubbard.RingPolynomial
public import Hubbard.RingTestScales

/-! # The derivative estimate in the thermal moment proposition -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open Finset Line RingMarked RingTest Real

variable (p : Model) {n N : ℕ}

theorem multiplier_bound (z : ℝ) {u : List ℕ} (h : u.sum ≤ N) :
    ‖multiplier p z u‖ ≤ |z| * exp (((N:ℝ)+1) * ‖χfactor p‖) := by
  rw [multiplier,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  have hh : ‖(2:ℂ)⁻¹‖ ≤ 1 := by rw [norm_inv]; norm_num
  refine (mul_le_of_le_one_left (by positivity) hh).trans
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  have hx : ‖χfactor p‖ ≤ exp ‖χfactor p‖ := by linarith [Real.add_one_le_exp ‖χfactor p‖]
  refine (pow_le_pow_left₀ (norm_nonneg _) hx _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Nat.cast_add,Nat.cast_one,add_comm]
  exact add_le_add_left (Nat.cast_le.mpr h) _

private def errorFactor (c : ℝ) (N : ℕ) :=
  exp (((N:ℝ)+1) * ‖χfactor p‖) *
    (2*((N:ℝ)*200^N) * exp (c * (((1+N:ℕ):ℝ)+1)^2))

private theorem errorFactor_nonneg (c : ℝ) (N : ℕ) : 0 ≤ errorFactor p c N := by
  unfold errorFactor
  positivity

private theorem errorFactor_cost {c C : ℝ} (hc : 0 < c) (hC : 204 + 4*c + ‖χfactor p‖ ≤ C)
    (N : ℕ) :
    exp ((N:ℝ)^2) * errorFactor p c N ≤ momentCost C N := by
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  have h₁ : (N:ℝ) ≤ exp N := by linarith [Real.add_one_le_exp N]
  have ha : (200:ℝ)^N ≤ exp ((N:ℝ)*200) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 200]) _
  have hcost : 2 * ((N:ℝ) * 200^N) ≤ exp 1 * (exp N * exp ((N:ℝ)*200)) :=
    mul_le_mul h₂ (mul_le_mul h₁ ha (by positivity) (by positivity)) (by positivity) (by positivity)
  unfold errorFactor
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcost (exp_pos _).le) (exp_pos _).le) (exp_pos _).le).trans ?_
  simp only [← exp_add,momentCost,exp_le_exp,Nat.cast_add,Nat.cast_one]
  have hN := Nat.cast_nonneg (α := ℝ) N
  have hχ := norm_nonneg (χfactor p)
  have hp : 2 ≤ C := by linarith
  have hr : ((N:ℝ)+1)^2 ≤ ((N:ℝ)+1)^C := by
    rw [← Real.rpow_natCast ((N:ℝ)+1) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; exact hp)
  refine le_trans ?_ (mul_le_mul hC hr (sq_nonneg _) (by linarith))
  nlinarith [mul_nonneg hN hc.le,mul_nonneg (sq_nonneg (N:ℝ)) hc.le,
    mul_nonneg hN hχ,mul_nonneg (sq_nonneg (N:ℝ)) hχ]

variable {ι : Type*}

/-- An ordered polynomial of total weight and number of factors bounded
by `N`, with the coefficient budget of the moment proposition. -/
def admissible (N : ℕ) (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ) : Prop :=
  (∀ i ∈ s, (∀ k ∈ q i, 0 < k) ∧ (q i).length ≤ N ∧ (q i).sum ≤ N) ∧
  ∑ i ∈ s, |z i| ≤ exp ((N:ℝ)^2)

/-- The commutator bound for arbitrary multiplication orders and real
coefficients. It holds on every even ring of length at least twelve. -/
theorem merror (hh : p.h = 0) (hu : p.U ≠ 0) :
    ∃ C₀ > (0:ℝ), ∀ C ≥ C₀, ∀ N : ℕ, ∀ (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ),
      admissible N s z q → ∀ (n : ℕ) (hn : 6 ≤ n),
        letI : NeZero n := ⟨by omega⟩
        ringNorm p (derivative p (test p s z q n)) ≤
          momentCost C N * ((2*n:ℕ):ℝ)^(-3/2:ℝ) := by
  obtain ⟨c,hc,he⟩ := expansion_bound p (bound p) ((show (1:ℝ) ≤ 2 by norm_num).trans
    (two_le_bound p))
  refine ⟨204+4*c+‖χfactor p‖,by positivity,?_⟩
  intro C hC N s z q h n hn
  let _ : NeZero n := ⟨by omega⟩
  let V := ((2*n:ℕ):ℝ)^(-3/2:ℝ)
  have hv : 0 ≤ V := by unfold V; positivity
  have hterm (i : ι) (hi : i ∈ s) :
      ringNorm p (multiplier p (z i) (q i) • derivative p (realWord p n (q i))) ≤
        |z i| * (errorFactor p c N * V) := by
    obtain ⟨hpos,hl,hw⟩ := h.1 i hi
    have hlen : ((q i).length:ℝ) ≤ N := by exact_mod_cast hl
    have hcost : 2 * (((q i).length:ℝ) * 200^(q i).sum) ≤ 2 * ((N:ℝ)*200^N) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hlen (pow_le_pow_right₀ (by norm_num) hw)
        (by positivity) (by positivity)) (by norm_num)
    have hx := (realWord_expansion p hh hu hn (q i) hpos).mono (Nat.add_le_add_left hw 1) hcost
    rw [ring_norm_smul]
    refine (mul_le_mul (multiplier_bound p (z i) hw) (he n _ _ _ hx)
      (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
    simp only [V,errorFactor,mul_assoc]
  rw [test_derivative]
  refine (ring_norm_sum p s _).trans ((sum_le_sum hterm).trans ?_)
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right h.2 (errorFactor_nonneg p c N)).trans
      (errorFactor_cost p hc hC N)) hv

end Hubbard.RingSeries
