module

public import Hubbard.LineCutSmooth
public import Hubbard.LineBandParseval

/-!
# Parseval costs of the original and differentiated bands

The same estimates apply at either sign and include all boundary indices.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line

def bandWeight (diff pos : Bool) (R : ℕ) : ℤ → ℂ :=
  if diff then forward (cutWeight pos R) else cutWeight pos R

def bandLoss (diff : Bool) (R : ℕ) : ℝ := if diff then (R:ℝ) else 1

def bandEnergy (D : Finset ℤ) (v : ℤ → ℂ) (R : ℕ) : ℝ :=
  (∑ i ∈ D, ‖v i‖^2) + (R:ℝ)^2*((Real.pi/2)^2*∑ i ∈ diffBand D, ‖v (i+1) - v i‖^2)

variable (diff pos : Bool) {R : ℕ}

theorem bandWeight_zero (hr : 0 < R) (i : ℤ) (hi : i ∉ cutBand pos R) :
    bandWeight diff pos R i = 0 := by
  cases diff
  · exact cutWeight_zero pos hr i hi
  · exact forward_cutWeight_zero pos hr i hi

theorem bandLoss_bounds (hr : 0 < R) :
    1 ≤ bandLoss diff R ∧ bandLoss diff R ≤ (R:ℝ) := by
  have h : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  cases diff <;> simp [bandLoss, h]

theorem bandWeight_bounds :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℕ}, 0 < R → ∀ diff pos i,
      ‖bandWeight diff pos R i‖ ≤ C / ((R:ℝ) * bandLoss diff R) ∧
      ‖forward (bandWeight diff pos R) i‖ ≤ C / ((R:ℝ)^2 * bandLoss diff R) := by
  obtain ⟨C,hC,h⟩ := cutWeight_smooth
  refine ⟨C,hC,?_⟩
  intro R hr diff pos i
  obtain ⟨h₁,h₂,h₃⟩ := h hr pos i
  cases diff
  · simpa only [bandWeight, bandLoss, Bool.false_eq_true, ↓reduceIte, mul_one] using And.intro h₁ h₂
  · simp only [bandWeight, bandLoss, ↓reduceIte]
    exact ⟨h₂.trans_eq (by ring), h₃.trans_eq (by ring)⟩

theorem diffBand_card (hr : 0 < R) : (diffBand (cutBand pos R)).card ≤ 4*R := by
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add_left Finset.card_image_le _).trans ?_)
  rw [card_cutBand]
  omega

theorem cutBand_energy :
    ∃ C : ℝ, 0 < C ∧ ∀ {R : ℕ}, 0 < R → ∀ diff pos,
      (∑ i ∈ cutBand pos R, ‖bandWeight diff pos R i‖) ≤ C ∧
      bandEnergy (cutBand pos R) (bandWeight diff pos R) R *
        (Real.sqrt R * bandLoss diff R)^2 ≤ C := by
  obtain ⟨A,ha,h⟩ := bandWeight_bounds
  let C := max (2*A) (2*A^2 + (Real.pi/2)^2 * (4*A^2))
  refine ⟨C, (by positivity : 0 < 2*A).trans_le (le_max_left ..), ?_⟩
  intro R hr diff pos
  let D := cutBand pos R
  let v := bandWeight diff pos R
  let d := bandLoss diff R
  have hd : 1 ≤ d := (bandLoss_bounds diff hr).1
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hr' : (0:ℝ) < R := by positivity
  have hD : (D.card:ℝ) ≤ 2*R := by
    exact_mod_cast (show D.card ≤ 2*R by rw [show D = cutBand pos R from rfl,card_cutBand]; omega)
  have hD' : ((diffBand D).card:ℝ) ≤ 4*R := by exact_mod_cast diffBand_card pos hr
  constructor
  · refine le_trans ?_ (show 2*A ≤ C from le_max_left ..)
    calc
      _ ≤ ∑ _i ∈ D, A / ((R:ℝ)*d) :=
        Finset.sum_le_sum (fun i _ => (h hr diff pos i).1)
      _ ≤ 2 * (R:ℝ) * (A / ((R:ℝ)*d)) := by
        rw [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hD (by positivity)
      _ = 2*A/d := by field_simp
      _ ≤ 2*A := div_le_self (by positivity) hd
  · have h₁ : (∑ i ∈ D, ‖v i‖^2) ≤ 2*(R:ℝ) * (A/((R:ℝ)*d))^2 := by
      refine (Finset.sum_le_sum (s := D) (fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h hr diff pos i).1 2)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hD (sq_nonneg _)
    have h₂ : (∑ i ∈ diffBand D, ‖v (i+1) - v i‖^2) ≤
        4*(R:ℝ) * (A/((R:ℝ)^2*d))^2 := by
      refine (Finset.sum_le_sum (s := diffBand D) (fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h hr diff pos i).2 2)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hD' (sq_nonneg _)
    refine le_trans ?_ (show 2*A^2 + (Real.pi/2)^2 * (4*A^2) ≤ C from le_max_right ..)
    rw [bandEnergy, mul_pow, Real.sq_sqrt hr'.le]
    refine (mul_le_mul_of_nonneg_right (add_le_add h₁ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ (sq_nonneg (Real.pi/2))) (sq_nonneg (R:ℝ))))
      (mul_nonneg hr'.le (sq_nonneg d))).trans_eq ?_
    field_simp

end Hubbard.Line
