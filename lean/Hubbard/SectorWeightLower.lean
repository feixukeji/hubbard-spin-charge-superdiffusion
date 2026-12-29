module

public import Hubbard.SectorWeightBlock
public import Hubbard.SectorWeightCasimir

/-!
# Uniform probabilities for the positive-spin and positive-eta-spin sectors

The witness block has length two. The rest of the chain is cut in equal
halves. Only fixed longitudinal projections enter the partition comparisons.
After restoration of the bonds the resulting estimate passes to the
positive Casimir sector by projection order.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator

namespace Hubbard.Sector
open Fock Line Thermal

variable {n L : ℕ} (j : Channel) (p : Model)

def positiveConstant := Real.exp (-(8*p.β)) * (twoSiteWeight j p * Real.exp (-(4*p.β)))

theorem positiveConstant_pos : 0 < positiveConstant j p :=
  mul_pos (Real.exp_pos _) (mul_pos (twoSiteWeight_pos _ _) (Real.exp_pos _))

theorem open_zero_lower (hβ : 0 ≤ p.β) (hh : p.h = 0) (hμ : p.μ = 0) (hn : 0 < n) :
    Real.exp (-(4*p.β)) / (2*(n:ℝ)+1)^2 ≤ (weight true true (n+n) p.β p.U p.μ p.h 0).re := by
  let a : Fin n := ⟨n-1, by omega⟩
  let b : Fin n := ⟨0, hn⟩
  have he := open_halves p (a := a) (b := b) (by dsimp [a]; omega) rfl
  have hc : Commute (Chain.H (n+n) p.U p.μ p.h) (zeroProjection true true (n+n)) :=
    projection_comm true true p _ _
  have hne : first n a ≠ second n b :=
    fun h => Set.disjoint_left.mp (halves_disjoint n) (Set.mem_range_self a) ⟨b,h.symm⟩
  have hn' : ‖splitH p n - Chain.H (n+n) p.U p.μ p.h‖ ≤ 2 := by
    rw [he, sub_sub_cancel]
    exact norm_bond_le_two hne
  have hg := gibbs_perturbation hβ (zeroProjection_self true true (n+n))
    (zeroProjection_sq true true (n+n)) (split_self p n)
    ((car_chain (n+n)).hamiltonian_selfAdjoint _ _ _ _ _) (split_comm true true p hn) hc hn'
  apply le_trans _ hg
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (split_lower true true p (fun _ => hh) (fun _ => hμ) n) (Real.exp_pos _).le)
  rw [show -(2*p.β*2) = -(4*p.β) by ring, ← mul_div_assoc, mul_one]

theorem polarized_lower_add (hβ : 0 ≤ p.β) (hh : p.h = 0) (hμ : p.μ = 0) (hn : 0 < n) :
    positiveConstant j p / (((2+(n+n) : ℕ):ℝ)+1)^2 ≤
      (ringExpect p (polarized j (2+(n+n)))).re := by
  apply le_trans _ (restore_parts j p hβ (by norm_num : 0 < 2) (show 0 < n+n by omega))
  apply le_trans _ (mul_le_mul_of_nonneg_left (parts_weight_ge j p 2 (n+n)) (Real.exp_pos _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (open_zero_lower p hβ hh hμ hn) (twoSiteWeight_pos j p).le) (Real.exp_pos _).le)
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_left (positiveConstant_pos j p).le (by positivity)
  push_cast
  nlinarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem polarized_lower (hβ : 0 ≤ p.β) (hh : p.h = 0) (hμ : p.μ = 0)
    (hL : Even L) (h4 : 4 ≤ L) :
    positiveConstant j p / ((L:ℝ)+1)^2 ≤ (ringExpect p (polarized j L)).re := by
  obtain ⟨k, hk⟩ := hL
  obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, 0 < n ∧ L = 2+(n+n) := ⟨k-1, by omega, by omega⟩
  exact polarized_lower_add j p hβ hh hμ hn

/-- The requested sector has a strictly positive, length-independent
coefficient multiplying the inverse square of one plus the length. -/
theorem positiveProjection_lower (hβ : 0 ≤ p.β) (hh : p.h = 0) (hμ : p.μ = 0)
    (hL : Even L) (h4 : 4 ≤ L) :
    positiveConstant j p / ((L:ℝ)+1)^2 ≤ (ringExpect p (positiveProjection j L)).re :=
  (polarized_lower j p hβ hh hμ hL h4).trans (gibbs_mono p.β
    ((car_chain L).hamiltonian_selfAdjoint _ _ _ _ _) (polarized_le_positive j L))

end Hubbard.Sector
