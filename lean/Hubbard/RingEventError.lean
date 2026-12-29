module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbing a time-ordered product with at most one marked event

In a noncommutative ring the marked factor stays in its time slot.
For complex scalars it can be moved to the front, giving the product
over the remaining indices. The estimates include the empty product.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.RingEvent
open Finset

variable {P : ℕ} {B δ C L : ℝ}

def coef (b : Bool) (F : Bool → Fin P → ℂ) : ℂ :=
  if b then ∑ i, F true i * ∏ j ∈ univ.erase i, F false j
  else ∏ i, F false i

section Ordered

variable {R : Type*} [NormedRing R] [NormOneClass R]

/-- Ordered coefficient. In a marked term only the factor at `i` is
replaced, and all products run in increasing order of the time index. -/
def orderedCoef (b : Bool) (F : Bool → Fin P → R) : R :=
  if b then ∑ i, (List.ofFn fun j => if j = i then F true j else F false j).prod
  else (List.ofFn (F false)).prod

theorem prod_bound {f : Fin P → R} (hf : ∀ i, ‖f i‖ ≤ B) :
    ‖(List.ofFn f).prod‖ ≤ B^P := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [List.ofFn_succ, List.prod_cons, pow_succ']
    exact norm_mul_le_of_le (hf 0) (ih fun i => hf i.succ)

/-- A telescoping bound with no commutation hypothesis. -/
theorem prod_error (hB : 1 ≤ B) {f g : Fin P → R}
    (hf : ∀ i, ‖f i‖ ≤ B) (hg : ∀ i, ‖g i‖ ≤ B) (he : ∀ i, ‖f i - g i‖ ≤ δ) :
    ‖(List.ofFn f).prod - (List.ofFn g).prod‖ ≤ (P : ℝ) * B^P * δ := by
  induction P with
  | zero => simp
  | succ P ih =>
    let x := (List.ofFn fun i : Fin P => f i.succ).prod
    let y := (List.ofFn fun i : Fin P => g i.succ).prod
    have ht : ‖x-y‖ ≤ (P : ℝ) * B^P * δ :=
      ih (fun i => hf i.succ) (fun i => hg i.succ) (fun i => he i.succ)
    have hy : ‖y‖ ≤ B^(P+1) := (prod_bound (f := fun i : Fin P => g i.succ)
      (fun i => hg i.succ)).trans (pow_le_pow_right₀ hB (Nat.le_succ P))
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    change ‖f 0 * x - g 0 * y‖ ≤ _
    rw [show f 0 * x - g 0 * y = f 0 * (x-y) + (f 0 - g 0) * y by
      rw [mul_sub, sub_mul, sub_add_sub_cancel]]
    refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le_of_le (hf 0) ht)
      (norm_mul_le_of_le (he 0) hy)).trans_eq ?_)
    rw [Nat.cast_succ, pow_succ]
    ring

theorem orderedCoef_error (b : Bool) (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    {F G : Bool → Fin P → R} (hF : ∀ t i, ‖F t i‖ ≤ B) (hG : ∀ t i, ‖G t i‖ ≤ B)
    (he : ∀ t i, ‖F t i - G t i‖ ≤ δ) :
    ‖orderedCoef b F - orderedCoef b G‖ ≤ (P : ℝ) * (P+1) * B^P * δ := by
  have h₀ : 0 ≤ B := zero_le_one.trans hB
  have hp : 0 ≤ (P : ℝ) := Nat.cast_nonneg _
  have hm : 0 ≤ (P : ℝ) * B^P * δ := by positivity
  unfold orderedCoef
  split
  · rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin P, (P : ℝ) * B^P * δ := by
        refine sum_le_sum fun i _ => prod_error hB ?_ ?_ ?_
        · intro j; split <;> apply hF
        · intro j; split <;> apply hG
        · intro j; split <;> apply he
      _ ≤ _ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm).trans_eq
          (by ring)
  · refine (prod_error hB (hF false) (hG false) (he false)).trans ?_
    exact (le_mul_of_one_le_left hm (le_add_of_nonneg_left hp)).trans_eq (by ring)

end Ordered

theorem coef_eq_ordered (b : Bool) (F : Bool → Fin P → ℂ) :
    coef b F = orderedCoef b F := by
  unfold coef orderedCoef
  split
  · refine sum_congr rfl fun i _ => ?_
    rw [Fin.prod_ofFn, ← mul_prod_erase _ _ (mem_univ i), ite_eq_left rfl]
    congr 1
    exact prod_congr rfl fun j hj => (ite_eq_right (mem_erase.mp hj).1).symm
  · exact (Fin.prod_ofFn _).symm

theorem coef_error (b : Bool) (hB : 1 ≤ B) (hδ : 0 ≤ δ) {F G : Bool → Fin P → ℂ}
    (hF : ∀ t i, ‖F t i‖ ≤ B) (hG : ∀ t i, ‖G t i‖ ≤ B)
    (he : ∀ t i, ‖F t i - G t i‖ ≤ δ) :
    ‖coef b F - coef b G‖ ≤ (P : ℝ) * (P+1) * B^P * δ := by
  rw [coef_eq_ordered, coef_eq_ordered]
  exact orderedCoef_error b hB hδ hF hG he

/-- Explicit exponent for the cost of the perturbation after time integration. -/
theorem factorial_cost_le (hB : 1 ≤ B) (hC : 0 ≤ C) (P : ℕ) :
    (P.factorial : ℝ)⁻¹ * P * (P+1) * B^P * C ≤
      Real.exp ((2+B+C) * ((P : ℝ)+1)^2) := by
  have hp := Nat.cast_nonneg (α := ℝ) P
  have hf : 1 ≤ (P.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos P
  have hf' : (P.factorial : ℝ)⁻¹ * P ≤ Real.exp P :=
    (mul_le_of_le_one_left hp (inv_le_one_of_one_le₀ hf)).trans
      (by linarith [Real.add_one_le_exp P])
  have hb : B^P ≤ Real.exp ((P : ℝ)*B) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans hB) (by linarith [Real.add_one_le_exp B]) _
  have hc : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  have hb₀ := zero_le_one.trans hB
  refine (mul_le_mul (mul_le_mul (mul_le_mul hf' (Real.add_one_le_exp P)
    (by positivity) (by positivity)) hb (by positivity) (by positivity))
    hc hC (by positivity)).trans ?_
  simp only [← Real.exp_add, Real.exp_le_exp]
  have h₁ : 1 ≤ ((P : ℝ)+1)^2 := by nlinarith
  have h₂ : (P : ℝ) ≤ ((P : ℝ)+1)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₂ hb₀, mul_le_mul_of_nonneg_right h₁ hC]

theorem factorial_cost (hB : 1 ≤ B) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ P : ℕ, (P.factorial : ℝ)⁻¹ * P * (P+1) * B^P * C ≤
      Real.exp (D * ((P : ℝ)+1)^2) :=
  ⟨2+B+C, by linarith, factorial_cost_le hB hC⟩

theorem orderedCoef_error_div {R : Type*} [NormedRing R] [NormOneClass R]
    (b : Bool) (hB : 1 ≤ B) (hC : 0 ≤ C) (hL : 0 < L)
    {F G : Bool → Fin P → R} (hF : ∀ t i, ‖F t i‖ ≤ B) (hG : ∀ t i, ‖G t i‖ ≤ B)
    (he : ∀ t i, ‖F t i - G t i‖ ≤ C/L) :
    (P.factorial : ℝ)⁻¹ * ‖orderedCoef b F - orderedCoef b G‖ ≤
      Real.exp ((2+B+C) * ((P : ℝ)+1)^2) / L := by
  refine (mul_le_mul_of_nonneg_left (orderedCoef_error b hB (div_nonneg hC hL.le) hF hG he)
    (by positivity : 0 ≤ (P.factorial : ℝ)⁻¹)).trans ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right (factorial_cost_le hB hC P) hL.le

theorem coef_error_div (b : Bool) (hB : 1 ≤ B) (hC : 0 ≤ C) (hL : 0 < L)
    {F G : Bool → Fin P → ℂ} (hF : ∀ t i, ‖F t i‖ ≤ B) (hG : ∀ t i, ‖G t i‖ ≤ B)
    (he : ∀ t i, ‖F t i - G t i‖ ≤ C/L) :
    ‖(coef b F - coef b G) / (P.factorial : ℂ)‖ ≤
      Real.exp ((2+B+C) * ((P : ℝ)+1)^2) / L := by
  rw [norm_div, Complex.norm_natCast, div_eq_inv_mul, coef_eq_ordered, coef_eq_ordered]
  exact orderedCoef_error_div b hB hC hL hF hG he

end Hubbard.Line.RingEvent
