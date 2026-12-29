module

public import Hubbard.SectorWeightProjection
public import Hubbard.SectorWeight
public import Hubbard.YangianEdgeSpin
import Mathlib.Algebra.Order.Chebyshev

/-!
# Half-chain probabilities and the symmetric matching estimate

Spin reversal acts only on the first label. Conjugating this reversal by
Shiba gives the second reversal with the complementary field retained.
The collision estimate is the finite Cauchy--Schwarz inequality for the
actual open-chain Gibbs probabilities.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder

namespace Hubbard.Sector
open Fock Thermal Yangian

variable (s q : Bool) (n : ℕ) (β U μ h : ℝ)

def weight (z : ℤ × ℤ) : ℂ :=
  gibbs β (Chain.H n U μ h) (projection s q annihilator z)

theorem weight_nonneg (z : ℤ × ℤ) : 0 ≤ weight s q n β U μ h z :=
  gibbs_projection_nonneg β ((car_chain n).hamiltonian_selfAdjoint _ _ _ _ _)
    (projection_self s q z) (projection_sq s q z)

theorem weight_sum : ∑ z ∈ labels n, weight s q n β U μ h z = 1 := by
  unfold weight gibbs
  rw [← Finset.sum_div, ← Matrix.trace_sum, ← Finset.mul_sum, projection_sum, mul_one]
  exact div_self (partition_ne_zero ((car_chain n).hamiltonian_selfAdjoint _ _ _ _ _) β)

theorem weight_flip_spin (hh : s = true → h = 0) (x y : ℤ) :
    weight s q n β U μ h (x,y) = weight s q n β U μ h (-x,y) := by
  have H : pick n x (-(total s .spin (annihilator (L := n)))) =
      pick n (-x) (total s .spin annihilator) := pick_total_neg _ _ _
  cases s with
  | false =>
    simp only [total, Bool.false_eq_true, ite_false, neg_zero] at H
    simp only [weight, projection, total, Bool.false_eq_true, ite_false, H]
  | true =>
    rw [hh rfl]
    have hs : total true .spin (flipCAR (L := n)) =
        -(total true .spin annihilator) := by
      simp only [total, ite_true, density, flipCAR_spin, Finset.sum_neg_distrib, smul_neg]
    have hq : total q .charge (flipCAR (L := n)) =
        total q .charge annihilator := by
      simp only [total, density, flipCAR_charge]
    have he := (same_H flipCAR U μ 0).gibbs_eq
      (projection_match true q flipCAR (x,y)) (car_chain n) (flipCAR_car n) β
    rw [flipCAR_H] at he
    unfold weight projection
    unfold projection at he
    rw [hs, hq, H] at he
    exact he

theorem weight_shiba (x y : ℤ) :
    weight s q n β U μ h (x,y) = weight q s n β (-U) h μ (y,x) := by
  obtain ⟨u, hH, hs, hq, _⟩ :=
    (car_chain n).shiba_conjugacy Chain.parity (Chain.openBonds n) Chain.open_colouring
  let Φ := Unitary.conjStarAlgAut ℂ (Chain.Space n) u
  have hK : Φ (Chain.H n U μ h) = Chain.H n (-U) h μ := hH U μ h
  have hs' : Φ (total s .spin annihilator) = total s .charge annihilator := by
    cases s <;> simp only [total, Φ, density, ite_true, Bool.false_eq_true, ite_false,
      map_zero, map_smul, map_sum, hs]
  have hq' : Φ (total q .charge annihilator) = total q .spin annihilator := by
    cases q <;> simp only [total, Φ, density, ite_true, Bool.false_eq_true, ite_false,
      map_zero, map_smul, map_sum, hq]
  have hP : Φ (projection s q annihilator (x,y)) =
      projection q s annihilator (y,x) := by
    rw [projection, map_mul, pick_map, pick_map, hs', hq', projection]
    exact (pick_total_comm s q .charge .spin x y).eq
  have he := gibbs_invariant u β (Chain.H n U μ h) (projection s q annihilator (x,y))
  rw [hK, hP] at he
  exact he.symm

theorem weight_symmetric (hh : s = true → h = 0) (hμ : q = true → μ = 0)
    (z : ℤ × ℤ) : weight s q n β U μ h z = weight s q n β U μ h (-z) := by
  obtain ⟨x,y⟩ := z
  rw [weight_flip_spin s q n β U μ h hh, weight_shiba, weight_flip_spin q s n β (-U) h μ hμ,
    ← weight_shiba s q n β U μ h (-x) (-y)]
  rfl

theorem labels_card (n : ℕ) : (labels n).card = (2*n + 1)^2 := by
  rw [labels, Finset.card_product, levels_card, sq]

theorem collision_lower (hh : s = true → h = 0) (hμ : q = true → μ = 0) :
    1 / (2*(n : ℝ) + 1)^2 ≤
      (∑ z ∈ labels n, weight s q n β U μ h z * weight s q n β U μ h (-z)).re := by
  let w := weight s q n β U μ h
  have hs : ∑ z ∈ labels n, (w z).re = 1 := by
    rw [← Complex.re_sum, show (∑ z ∈ labels n, w z) = 1 from weight_sum .., Complex.one_re]
  have hterm (z : ℤ × ℤ) : (w z * w (-z)).re = (w z).re^2 := by
    have he : w z = w (-z) := weight_symmetric s q n β U μ h hh hμ z
    have hi : (w z).im = 0 := (Complex.nonneg_iff.mp (weight_nonneg s q n β U μ h z)).2.symm
    rw [← he, Complex.mul_re, hi, zero_mul, sub_zero, sq]
  change _ ≤ (∑ z ∈ labels n, w z * w (-z)).re
  rw [Complex.re_sum]
  simp_rw [hterm]
  rw [div_le_iff₀ (by positivity), mul_comm]
  have hc := sq_sum_le_card_mul_sum_sq (s := labels n) (f := fun z => (w z).re)
  rw [hs, one_pow, labels_card] at hc
  push_cast at hc
  exact hc

end Hubbard.Sector
