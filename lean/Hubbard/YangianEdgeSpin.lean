module

public import Hubbard.YangianReflection
public import Hubbard.LineBulkDensity

/-!
# Spin-flip symmetry and uniform boundary-pair decay

In zero field the endpoint correlation in (finiteedge) is exactly a
connected covariance. Both the symmetry and the estimate concern the
physical finite Fock space.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Yangian
open Fock Spin
attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : ℕ}

def flipCAR (i : Fin L) (s : Spin) := annihilator i (opp s)

theorem flipCAR_car (L : ℕ) : CAR (flipCAR (L := L)) where
  aa i s j t := (car_chain L).aa _ _ _ _
  diag i s := (car_chain L).diag _ _
  off i s j t h := (car_chain L).off _ _ _ _ (h.imp_right fun hs he =>
    hs (by simpa using congrArg opp he))

theorem spinZ_commute (i j : Fin L) :
    Commute (spinZ annihilator i) (spinZ annihilator j) := by
  have he (s : Spin) : num annihilator j s = hop annihilator j j s := rfl
  rw [commute_iff_lie_eq]
  simp only [spinZ, smul_lie, lie_smul, sub_lie, lie_sub]
  simp only [show ∀ s t, ⁅num annihilator i s, num annihilator j t⁆ = 0 from
    fun s t => by rw [he t, (car_chain L).num_hop, sub_self], sub_self, smul_zero]

lemma flipCAR_interaction (i : Fin L) :
    interaction flipCAR i = interaction annihilator i := by
  have h : Commute (num annihilator i up) (num annihilator i down) := by
    rw [commute_iff_lie_eq, show num annihilator i down = hop annihilator i i down from rfl,
      (car_chain L).num_hop, sub_self]
  unfold interaction
  change (num annihilator i down - _) * (num annihilator i up - _) = _
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, h.eq]
  abel

lemma flipCAR_bond (i j : Fin L) :
    bond flipCAR i j = bond annihilator i j := by
  have h (x y : Fin L) (s : Spin) : hop flipCAR x y s = hop annihilator x y (opp s) := rfl
  simp only [bond, h, opp]
  abel

lemma flipCAR_charge (i : Fin L) : charge flipCAR i = charge annihilator i := by
  rw [charge, charge, add_comm (num flipCAR i up)]
  rfl

lemma flipCAR_spin (i : Fin L) : spinZ flipCAR i = -spinZ annihilator i := by
  rw [spinZ, spinZ, ← smul_neg, neg_sub]
  rfl

theorem flipCAR_H (L : ℕ) (U μ : ℝ) :
    hamiltonian flipCAR Finset.univ (Chain.openBonds L) U μ 0 = Chain.H L U μ 0 := by
  simp only [Chain.H, hamiltonian, flipCAR_bond, flipCAR_interaction, flipCAR_charge,
    Complex.ofReal_zero, mul_zero, zero_smul]

theorem finite_spin_zero (β U μ : ℝ) (i : Fin L) :
    Thermal.gibbs β (Chain.H L U μ 0) (spinZ annihilator i) = 0 := by
  have h := (same_H flipCAR U μ 0).gibbs_eq (same_spin flipCAR i)
    (car_chain L) (flipCAR_car L) β
  rw [flipCAR_H, flipCAR_spin] at h
  simp only [Thermal.gibbs, mul_neg, Matrix.trace_neg, neg_div] at h
  exact neg_eq_self.mp h.symm

end Hubbard.Yangian

namespace Hubbard.Line
open Fock Yangian

variable (p : Model) {L : ℕ}

theorem open_spin_zero (hf : p.h = 0) (i : Fin L) :
    openExpect p (spinZ annihilator i) = 0 := by
  rw [openExpect, hf, finite_spin_zero]

theorem state_spin_zero (hf : p.h = 0) (x : ℤ) :
    state p (densityOp .spin x) = 0 := by
  refine tendsto_nhds_unique ((densityAt_local .spin x).quasi.tendsto_state p)
    (tendsto_const_nhds.congr ?_)
  intro n
  rw [finite, expect, H_full, hf]
  exact (finite_spin_zero _ _ _ (site n x)).symm

theorem open_spin_bound (hf : p.h = 0) (i j : Fin L) :
    ‖openExpect p (spinZ annihilator i * spinZ annihilator j)‖ ≤
      8 * rate p ^ (openPos j-openPos i).natAbs := by
  have h := openMatch_cov p (openMatch_density .spin i) (openMatch_density .spin j)
  rw [openCov, density, open_spin_zero p hf i, zero_mul, sub_zero] at h
  rw [h]
  exact density_cov_tail p .spin _ (openSites_mem_box (openPos_mem i))
    (openSites_mem_box (openPos_mem j))

theorem edge_spin_bound (hf : p.h = 0) (i : Fin (L+1)) :
    ‖openExpect p (spinZ annihilator 0 * spinZ annihilator i)‖ ≤ 8 * rate p ^ i.val := by
  simpa only [openPos, Fin.val_zero, Nat.cast_zero, zero_add, add_sub_cancel_right,
    Int.natAbs_natCast] using open_spin_bound p hf 0 i

end Hubbard.Line
