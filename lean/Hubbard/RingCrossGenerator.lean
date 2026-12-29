module

public import Hubbard.RingLocalGeneratorEntries

/-!
# A two-body event between distinct traces on the physical ring

The extra label `none` represents the longitudinal spin. Both ordinary
spin insertions and linear auxiliary tiles are expanded in the three
Cartesian spin components. Reflection cancels the full marked sum, and
isotropy reduces the unmarked sum to one longitudinal row.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingCrossGenerator
open Fock RingMarked Finset
open Insertion (axes e sum_axes)
open RingTripleLimit (S index)

abbrev α := Option (Fin 2 × Fin 2)

def c (a : α) (u : Axis) : ℂ :=
  match a with
  | some (i,j) => e u i j
  | none => if u = .z then 1 else 0

variable (p : Model) (n : ℕ) [NeZero n]

def X (a : α) (x : Fin (2*n)) : Chain.Space (2*n) :=
  match a with
  | some (i,j) => RingSeries.tile annihilator p.U x 0 1 1 i j
  | none => spinZ annihilator x

private theorem aux_expand {A : Type*} [Ring A] [Algebra ℂ A] (P : AuxSplit.Vec A)
    (i j : Fin 2) : AuxSplit.aux P i j = ∑ u ∈ axes, e u i j • P (index u) := by
  fin_cases i <;> fin_cases j <;>
    simp [sum_axes, e, Insertion.basis, index, AuxSplit.aux, AuxSplit.twiceAux] <;> module

theorem X_eq (a : α) (x : Fin (2*n)) :
    X p n a x = ∑ u ∈ axes, c a u • S u x := by
  rcases a with _ | ⟨i,j⟩
  · simp [X, c]
    rfl
  · have he := RingLocalGenerator.V_linear p n x.val
    rw [RingLocalGenerator.V, Fin.cast_val_eq_self] at he
    rw [X, he, aux_expand]
    rfl

/-- No conjugation of either auxiliary coefficient: the physical
observables occur in the given product order. -/
theorem sum_eq (a b : α) (mark : Bool) :
    (∑ x : Fin (2*n), observe p mark (X p n a 0 * X p n b x)) =
      ∑ u ∈ axes, ∑ v ∈ axes, (c a u * c b v) *
        ∑ x : Fin (2*n), observe p mark (S u 0 * S v x) := by
  have he (x : Fin (2*n)) :
      observe p mark (X p n a 0 * X p n b x) =
        ∑ u ∈ axes, ∑ v ∈ axes, (c a u * c b v) * observe p mark (S u 0 * S v x) := by
    rw [X_eq, X_eq, Finset.sum_mul, observe_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, observe_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, observe_smul, observe_smul, mul_assoc]
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun v _ => (Finset.mul_sum ..).symm

/-- The marked event vanishes exactly, also at contact and at the antipode. -/
theorem marked_zero (a b : α) :
    ∑ x : Fin (2*n), observe p true (X p n a 0 * X p n b x) = 0 := by
  rw [sum_eq]
  refine sum_eq_zero fun u _ => sum_eq_zero fun v _ => ?_
  have he : ∑ x : Fin (2*n), observe p true (S u 0 * S v x) = 0 := by
    simp only [observe, insertCurrent, ite_true, ← mul_assoc]
    exact RingReflection.total_spin_pair_sum_zero p (NeZero.pos n) 0 (index u) (index v)
  rw [he, mul_zero]

def coefficient (a b : α) := ∑ u ∈ axes, c a u * c b u

private theorem axis_row (hh : p.h = 0) (u v : Axis) :
    (∑ x : Fin (2*n), observe p false (S u 0 * S v x)) =
      if index u = index v then (∑ x, RingSpinMean.entry p n x) else 0 := by
  simp only [observe, insertCurrent, Bool.false_eq_true, ite_false, one_mul, S]
  by_cases h : index u = index v
  · rw [ite_eq_left h]
    refine sum_congr rfl fun x _ => ?_
    rw [RingSpinMean.spin_pair p hh, ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    refine sum_eq_zero fun x _ => ?_
    rw [RingSpinMean.spin_pair p hh, ite_eq_right h]

theorem unmarked_eq (hh : p.h = 0) (a b : α) :
    (∑ x : Fin (2*n), observe p false (X p n a 0 * X p n b x)) =
      coefficient a b * ∑ x, RingSpinMean.entry p n x := by
  rw [sum_eq]
  simp only [axis_row p n hh, coefficient, sum_axes, index]
  norm_num
  ring

private def cost : ℝ := ∑ a : α, ∑ b : α, ‖coefficient a b‖

private theorem coefficient_le (a b : α) : ‖coefficient a b‖ ≤ cost := by
  have he (i : α) : 0 ≤ ∑ j : α, ‖coefficient i j‖ := sum_nonneg fun _ _ => norm_nonneg _
  exact (single_le_sum (f := fun j => ‖coefficient a j‖) (fun _ _ => norm_nonneg _)
    (mem_univ b)).trans (single_le_sum (fun i _ => he i) (mem_univ a))

/-- The same constant applies to all auxiliary entries, the longitudinal
spin label, and both choices of the current insertion. -/
theorem limit (hh : p.h = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 8 ≤ n → ∀ (a b : α) (mark : Bool),
      ‖(susceptibility p .spin : ℂ)⁻¹ *
          (∑ x : Fin (2*n), observe p mark (X p n a 0 * X p n b x)) -
        (if mark then 0 else ∑ u ∈ axes, c a u * c b u)‖ ≤ C / ((2*n : ℕ) : ℝ) := by
  obtain ⟨B, hB, hs⟩ := RingSpinMean.spin_mean_bounds p hh
  let χ : ℂ := susceptibility p .spin
  have hχ : χ ≠ 0 := Complex.ofReal_ne_zero.mpr (susceptibility_pos p .spin).ne'
  have hc := (norm_nonneg _).trans (coefficient_le none none)
  have hC : 0 < ‖χ⁻¹‖ * cost * B + 1 := by positivity
  refine ⟨_, hC, ?_⟩
  intro n inst hn a b mark
  cases mark
  · change ‖χ⁻¹ * (∑ x : Fin (2*n), observe p false (X p n a 0 * X p n b x)) -
        coefficient a b‖ ≤ _
    let Z := ∑ x, RingSpinMean.entry p n x
    have hz : ‖Z - χ‖ ≤ B / ((2*n : ℕ) : ℝ) := (hs n hn).1
    have he : χ⁻¹ * (coefficient a b * Z) - coefficient a b =
        χ⁻¹ * coefficient a b * (Z-χ) := by
      rw [mul_sub, mul_right_comm χ⁻¹ _ χ, inv_mul_cancel₀ hχ, one_mul, mul_assoc]
    rw [unmarked_eq p n hh, he, norm_mul, norm_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (coefficient_le a b) (norm_nonneg _))
      hz (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  · rw [marked_zero, mul_zero, ite_eq_left rfl, sub_zero, norm_zero]
    exact div_nonneg hC.le (by positivity)

end Hubbard.Line.RingCrossGenerator
