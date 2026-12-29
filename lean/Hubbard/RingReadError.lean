module

public import Hubbard.RingTransfer
import Hubbard.TraceTensor

/-!
# Perturbations of the normalized transfer power

The number of states is `(2*(K+1))^s.length`. Its square suffices to
convert the entrywise estimate to an operator-norm estimate, with a
quadratic exponent in the degree bound. The ordered product uses at
most `D` factors, and the perturbation retains the divisor `L`.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open Line.RingEvent Finset Real

private theorem single_norm {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) (z : ℂ) :
    ‖Matrix.single i j z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_single,
    Matrix.single_mul_single_same, ← Matrix.diagonal_single, Matrix.l2_opNorm_diagonal,
    Pi.norm_single, norm_mul, norm_star, sq]

private theorem matrix_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} {r : ℝ} (h : ∀ i j, ‖X i j‖ ≤ r) :
    ‖X‖ ≤ (Fintype.card ι : ℝ)^2 * r := by
  rw [Matrix.matrix_eq_sum_single X]
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, r :=
      (norm_sum_le ..).trans (sum_le_sum fun i _ =>
        (norm_sum_le ..).trans (sum_le_sum fun j _ => (single_norm i j _).le.trans (h i j)))
    _ = _ := by simp [sq, mul_assoc]

/-- Operator-norm version, keeping the time count and the number of
allowed starting indices explicit. -/
theorem readPower_norm_error {K : ℕ} (s : Slots) (P : ℕ) {A δ : ℝ}
    (hA : 1 ≤ A) (hδ : 0 ≤ δ)
    {F G : Bool → Matrix (Fin s.length → Level K) (Fin s.length → Level K) ℂ}
    (hF : ∀ c, ‖F c‖ ≤ A) (hG : ∀ c, ‖G c‖ ≤ A) (he : ∀ c, ‖F c - G c‖ ≤ δ)
    (b : Bool) :
    ‖readPower s P b F - readPower s P b G‖ ≤
      ((starts s).card : ℝ) * ((P : ℝ)*(P+1)*A^P*δ) := by
  have h := orderedCoef_error b hA hδ (F := fun c (_ : Fin P) => F c)
    (G := fun c (_ : Fin P) => G c) (fun c _ => hF c) (fun c _ => hG c) (fun c _ => he c)
  have hf : 1 ≤ (P.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos P
  rw [readPower, readPower, ← sub_div, norm_div, Complex.norm_natCast, ← sum_sub_distrib]
  refine (div_le_self (norm_nonneg _) hf).trans ((norm_sum_le ..).trans ?_)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x _ => ?_
  rw [← Matrix.sub_apply]
  exact (TraceTensor.norm_entry_le ..).trans h

private theorem level_cost {k K D : ℕ} {B : ℝ} (hB : 0 ≤ B) (hK : K ≤ D) (hk : k ≤ D) :
    (Fintype.card (Fin k → Level K) : ℝ)^2 * (2 * (B * ((k : ℝ)+1)^2)) ≤
      exp ((4+2*B) * ((D : ℝ)+1)^2) := by
  have hK' : (K : ℝ) ≤ D := Nat.cast_le.mpr hK
  have hk' : (k : ℝ) ≤ D := Nat.cast_le.mpr hk
  have hdim : (Fintype.card (Fin k → Level K) : ℝ) ≤ exp (2*((D : ℝ)+1)^2) := by
    simp only [Level, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    have hb : ((K : ℝ)+1)*2 ≤ exp (((K : ℝ)+1)*2) := by
      linarith [add_one_le_exp (((K : ℝ)+1)*2)]
    refine (pow_le_pow_left₀ (by positivity) hb k).trans ?_
    rw [← exp_nat_mul, exp_le_exp]
    have h := mul_le_mul (show (k : ℝ) ≤ (D : ℝ)+1 by linarith)
      (add_le_add_left hK' 1) (by positivity) (by positivity)
    linarith
  have he : 2 * (B * ((k : ℝ)+1)^2) ≤ exp (2*B*((D : ℝ)+1)^2) := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_left hk' 1) 2) (by positivity : 0 ≤ 2*B)).trans ?_
    linarith [add_one_le_exp (2*B*((D : ℝ)+1)^2)]
  rw [add_mul (4 : ℝ), exp_add]
  refine mul_le_mul ((pow_le_pow_left₀ (by positivity) hdim 2).trans_eq ?_) he
    (by positivity) (by positivity)
  rw [sq, ← exp_add]
  congr 1
  ring

private theorem power_cost {s : Slots} {P D : ℕ} {a : ℝ}
    (ha : 0 ≤ a) (hP : P ≤ D) (hs : s.length ≤ D) :
    ((starts s).card : ℝ) * ((P : ℝ)*(P+1)*exp (a*((D : ℝ)+1)^2)^P *
      exp (a*((D : ℝ)+1)^2)) ≤ exp ((a+3)*((D : ℝ)+1)^3) := by
  have hP' : (P : ℝ) ≤ D := Nat.cast_le.mpr hP
  have h₀ : (P : ℝ) ≤ exp D := by linarith [add_one_le_exp D]
  have h₁ : (P : ℝ)+1 ≤ exp D := by linarith [add_one_le_exp D]
  have h₂ : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  have hc : ((starts s).card : ℝ) ≤ exp D := by
    have hc' : ((starts s).card : ℝ) ≤ (2 : ℝ)^s.length := by exact_mod_cast starts_le s
    refine hc'.trans ((pow_le_pow_left₀ (by norm_num) h₂ _).trans ?_)
    rw [← exp_nat_mul, mul_one, exp_le_exp]
    exact Nat.cast_le.mpr hs
  calc
    _ ≤ exp D * (exp D * exp D * exp (a*((D : ℝ)+1)^2)^P * exp (a*((D : ℝ)+1)^2)) := by
      gcongr
    _ ≤ _ := by
      rw [← exp_nat_mul]
      simp only [← exp_add, exp_le_exp]
      have hd : (D : ℝ)+1 ≤ ((D : ℝ)+1)^3 := le_self_pow₀ (by simp) (by decide)
      linarith only [hd, mul_le_mul_of_nonneg_right hP' (by positivity : 0 ≤ a*((D : ℝ)+1)^2)]

/-- Uniform perturbation estimate for either mark, with a constant
independent of the number of slots, degree cutoff and time count. -/
theorem readPower_error (B : ℝ) (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ (D K P : ℕ) (s : Slots), K ≤ D → P ≤ D → s.length ≤ D →
      ∀ L : ℝ, 1 ≤ L →
      ∀ F G : Bool → Matrix (Fin s.length → Level K) (Fin s.length → Level K) ℂ,
      (∀ b x y, ‖G b x y‖ ≤ B*((s.length : ℝ)+1)^2) →
      (∀ b x y, ‖F b x y - G b x y‖ ≤ B*((s.length : ℝ)+1)^2/L) →
      ∀ b, ‖readPower s P b F - readPower s P b G‖ ≤ exp (C*((D : ℝ)+1)^3)/L := by
  refine ⟨4+2*B+3, by linarith, ?_⟩
  intro D K P s hK hP hs L hL F G hG he b
  let r := B*((s.length : ℝ)+1)^2
  let A := exp ((4+2*B)*((D : ℝ)+1)^2)
  have hB₀ := zero_le_one.trans hB
  have hL₀ := zero_lt_one.trans_le hL
  have hr : 0 ≤ r := by unfold r; positivity
  have hA : 1 ≤ A := one_le_exp_iff.mpr (by positivity)
  have hc := level_cost hB₀ hK hs
  have hc' : (Fintype.card (Fin s.length → Level K) : ℝ)^2 * r ≤ A :=
    (mul_le_mul_of_nonneg_left (by linarith : r ≤ 2*r) (sq_nonneg _)).trans hc
  have hG' (c : Bool) : ‖G c‖ ≤ A := (matrix_bound (hG c)).trans hc'
  have hF' (c : Bool) : ‖F c‖ ≤ A := by
    refine (matrix_bound (X := F c) (r := 2*r) ?_).trans hc
    intro i j
    refine (norm_le_norm_sub_add _ (G c i j)).trans ?_
    exact (add_le_add ((he c i j).trans (div_le_self hr hL)) (hG c i j)).trans_eq (two_mul r).symm
  have he' (c : Bool) : ‖F c - G c‖ ≤ A/L := by
    refine (matrix_bound (X := F c - G c) (r := r/L) (fun i j => he c i j)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc' hL₀.le
  refine (readPower_norm_error s P hA (div_nonneg (zero_le_one.trans hA) hL₀.le)
    hF' hG' he' b).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (power_cost (by positivity : 0 ≤ 4+2*B) hP hs) hL₀.le

end Hubbard.RingSeries
