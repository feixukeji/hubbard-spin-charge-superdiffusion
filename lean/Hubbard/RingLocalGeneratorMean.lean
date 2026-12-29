module

public import Hubbard.RingLocalGeneratorEntries

/-!
# The unmarked local generator

The bond current has zero mean by total spin rotation. Isotropy reduces
the ordered spin pairs to a single longitudinal half-row; the scalar
singleton supplies the missing half of the diagonal at separation zero.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingLocalGenerator
open Fock RingMarked Finset
open RingTripleLimit (S index)
open Insertion (axes e basis sum_axes)
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Model) (n : ℕ) [NeZero n]

theorem current_unmarked (hh : p.h = 0) (a : Axis) : current p n false a = 0 := by
  let X := AuxPhysical.j annihilator (0 : Fin (2*n)) (0+1)
  let u := index a
  have hr : AuxSplit.Rotates (AuxPhysical.M annihilator univ) X :=
    AuxPhysical.M_rotates_j (car_chain (2*n)) (mem_univ _) (mem_univ _)
  have he : ⁅AuxPhysical.M (annihilator (L := 2*n)) univ (AuxSplit.nextAxis u),
      X (AuxSplit.prevAxis u)⁆ = Complex.I • X u := by
    refine (hr (AuxSplit.nextAxis u) (AuxSplit.prevAxis u)).trans ?_
    unfold u
    cases a <;> rfl
  have h := gibbs_lie_of_commute (RingSpinMean.total_commutes (L := 2*n) p hh
    (AuxSplit.nextAxis u)) p.β (X (AuxSplit.prevAxis u))
  rw [he, Thermal.gibbs, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_div_assoc] at h
  rw [current, observe, insertCurrent, ite_eq_right (by decide), one_mul]
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

def positiveRow := ∑ r ∈ Ico 1 n, RingSpinMean.entry p n (r : Fin (2*n))

def moment := RingSpinMean.entry p n 0 + 2 * positiveRow p n

def squares : AuxSplit.Mat ℂ := ∑ a ∈ axes, e a * e a

theorem basis_square (a : Axis) :
    e a * e a = (-1/4 : ℂ) • (1 : AuxSplit.Mat ℂ) := by
  have hd : AuxSplit.dot (basis a) (basis a) = 1 := by
    cases a <;> simp [basis, AuxSplit.dot, Fin.sum_univ_three]
  have hx : AuxSplit.cross (basis a) (basis a) = 0 := by
    funext i
    simp only [AuxSplit.cross, Pi.zero_apply]
    exact sub_eq_zero.mpr (mul_comm _ _)
  rw [e, AuxSplit.aux_mul, hd, hx, map_one, map_zero, smul_zero, add_zero]

private theorem unmarked_pair (hh : p.h = 0) (a d : Axis) :
    pair p n false a d = if index a = index d then positiveRow p n else 0 := by
  simp only [pair, observe, insertCurrent, Bool.false_eq_true, ite_false, one_mul, S]
  by_cases h : index a = index d
  · rw [ite_eq_left h]
    refine sum_congr rfl fun r _ => ?_
    rw [RingSpinMean.spin_pair p hh, ite_eq_left h]
    rfl
  · rw [ite_eq_right h]
    refine sum_eq_zero fun r _ => ?_
    rw [RingSpinMean.spin_pair p hh, ite_eq_right h]

private theorem unmarked_pair_sum (hh : p.h = 0) :
    (∑ a ∈ axes, ∑ d ∈ axes, pair p n false a d • (e a * e d)) =
      positiveRow p n • squares := by
  simp only [squares, sum_axes, unmarked_pair p n hh, index, smul_add]
  norm_num

private theorem unmarked_square (hh : p.h = 0) :
    observe p false (square n) = RingSpinMean.entry p n 0 +
      RingSpinMean.entry p n 0 + RingSpinMean.entry p n 0 := by
  have hs (a : Axis) : observe p false (S a (0 : Fin (2*n)) * S a 0) =
      RingSpinMean.entry p n 0 := by
    rw [observe, insertCurrent, ite_eq_right (by decide), one_mul, S,
      RingSpinMean.spin_pair p hh, ite_eq_left rfl]
    rfl
  rw [square, observe_sum, sum_axes, hs, hs, hs]

theorem generator_unmarked (hh : p.h = 0) :
    generator p n false =
      ((susceptibility p .spin : ℂ)⁻¹ * (1/2) * moment p n) • squares := by
  rw [generator, unmarked_pair_sum p n hh, unmarked_square p n hh, ← Complex.coe_smul,
    Complex.ofReal_inv]
  simp only [current_unmarked p n hh, zero_smul, sum_const_zero, add_zero, squares, sum_axes,
    basis_square, moment]
  module

theorem unmarked_bound (hh : p.h = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 8 ≤ n →
      ‖generator p n false - (1/2 : ℂ) • squares‖ ≤ C / ((2*n : ℕ) : ℝ) := by
  obtain ⟨B, hB, hs⟩ := RingSpinMean.spin_mean_bounds_axes p hh
  let χ : ℂ := susceptibility p .spin
  have hχ : χ ≠ 0 := Complex.ofReal_ne_zero.mpr (susceptibility_pos p .spin).ne'
  refine ⟨‖χ⁻¹ * (1/2)‖ * B * ‖squares‖ + 1, by positivity, ?_⟩
  intro n inst hn
  have he : ‖moment p n - χ‖ ≤ B / ((2*n : ℕ) : ℝ) := by
    have h := (hs n hn 2 2).2
    rw [ite_eq_left rfl] at h
    exact h
  have hscale : χ⁻¹ * (1/2) * moment p n - 1/2 = χ⁻¹ * (1/2) * (moment p n - χ) := by
    rw [mul_sub, mul_right_comm χ⁻¹ _ χ, inv_mul_cancel₀ hχ, one_mul]
  rw [generator_unmarked p n hh, ← sub_smul, hscale, norm_smul, norm_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (norm_nonneg _))
    (norm_nonneg _)).trans ?_
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end Hubbard.Line.RingLocalGenerator
