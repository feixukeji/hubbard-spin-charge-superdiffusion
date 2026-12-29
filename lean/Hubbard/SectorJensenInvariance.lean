module

public import Hubbard.SectorJensenShift
public import Hubbard.LineRingWindowSum

/-! # Translation invariance of the Hamiltonian and thermal state on the physical ring -/

@[expose] public section
noncomputable section

open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock Thermal

variable {L : ℕ} [NeZero L] (p : Model) (a : Fin L)

theorem ringShift_bond (i j : Fin L) :
    ringShift a (bond annihilator i j) = bond annihilator (i+a) (j+a) := by
  simp only [bond, hop, map_add, map_mul, map_star, ringShift_annihilator]

theorem ringShift_interaction (i : Fin L) :
    ringShift a (interaction annihilator i) = interaction annihilator (i+a) := by
  simp only [interaction, num, hop, map_sub, map_mul, map_star, map_smul, map_one,
    ringShift_annihilator]

theorem ringShift_density (q : Channel) (i : Fin L) :
    ringShift a (density annihilator q i) = density annihilator q (i+a) := by
  cases q <;> simp only [density, charge, spinZ, num, hop, map_add, map_sub, map_star,
    map_mul, map_smul, map_one, ringShift_annihilator]

theorem ringShift_total_density (q : Channel) :
    ringShift a (∑ i, density annihilator q i) = ∑ i, density annihilator q i := by
  simp only [map_sum, ringShift_density]
  exact Equiv.sum_comp (Equiv.addRight a) (density annihilator q)

theorem ringShift_H : ringShift a (ringH p L) = ringH p L := by
  have hb : ringShift a (∑ e ∈ Chain.ringBonds L, bond annihilator e.1 e.2) =
      ∑ e ∈ Chain.ringBonds L, bond annihilator e.1 e.2 := by
    rw [RingWindow.sum_ringBonds (fun e => bond annihilator e.1 e.2),map_sum]
    simp only [ringShift_bond, add_right_comm _ (1 : Fin L) a]
    exact Equiv.sum_comp (Equiv.addRight a) (fun i => bond annihilator i (i+1))
  have hi : ringShift a (∑ i, interaction annihilator i) = ∑ i, interaction annihilator i := by
    simp only [map_sum, ringShift_interaction]
    exact Equiv.sum_comp (Equiv.addRight a) (interaction annihilator)
  have hs : ringShift a (∑ i, spinZ annihilator i) = ∑ i, spinZ annihilator i :=
    ringShift_total_density a .spin
  have hc : ringShift a (∑ i, charge annihilator i) = ∑ i, charge annihilator i :=
    ringShift_total_density a .charge
  simp only [ringH, hamiltonian, map_sub, map_add, map_neg, map_smul, hb, hi, hs, hc]

theorem ringShift_expect (X : Chain.Space L) :
    ringExpect p (ringShift a X) = ringExpect p X := by
  have h := (ringShift_graph a (ringH p L)).gibbs_eq (ringShift_graph a X) (car_chain L)
    (RingShift.car a) p.β
  rw [ringShift_H] at h
  exact h.symm

theorem ringShift_evolve (X : Chain.Space L) (t : ℝ) :
    ringShift a (evolve t (ringH p L) X) = evolve t (ringH p L) (ringShift a X) := by
  simp only [evolve, map_mul, ringShift_exp, map_smul, ringShift_H]

end Hubbard.Line
