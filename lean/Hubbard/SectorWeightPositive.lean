module

public import Hubbard.SectorWeightSymmetry

/-!
# The nonzero longitudinal subspace inside the positive-spin sector

The two-site state with both spins up has doubled spin two and charge zero.
The doubly occupied two-site state has doubled charge two and spin zero.
Both have strictly positive probability at every finite temperature.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Hubbard.Sector
open Line Fock Thermal

variable {n L : ℕ} (j : Channel)

def complement (j : Channel) (L : ℕ) : Chain.Space L :=
  match j with
  | .spin => zeroProjection false true L
  | .charge => zeroProjection true false L

def target : Channel → ℤ × ℤ
  | .spin => (2,0)
  | .charge => (0,2)

def polarized (L : ℕ) := projection true true (annihilator (L := L)) (target j)

theorem complement_self (L : ℕ) : star (complement j L) = complement j L := by
  cases j <;> exact zeroProjection_self _ _ _

theorem complement_sq (L : ℕ) : complement j L * complement j L = complement j L := by
  cases j <;> exact zeroProjection_sq _ _ _

theorem polarized_self (L : ℕ) : star (polarized j L) = polarized j L :=
  projection_self _ _ _

theorem polarized_sq (L : ℕ) : polarized j L * polarized j L = polarized j L :=
  projection_sq _ _ _

theorem polarized_comm (p : Model) (L : ℕ) : Commute (ringH p L) (polarized j L) :=
  projection_comm true true p _ _

theorem complement_polarized (L : ℕ) : complement j L * polarized j L = polarized j L := by
  cases j <;> rw [complement, zeroProjection, polarized, projection_physical, projection_physical,
    Matrix.diagonal_mul_diagonal] <;> congr 1 <;> funext t <;> simp [label, value, Prod.ext_iff, target]
  all_goals split_ifs <;> simp_all

theorem total_polarized (L : ℕ) :
    total true j annihilator * polarized j L = (2 : ℂ) • polarized j L := by
  have ht : total true j (annihilator (L := L)) =
      Matrix.diagonal fun t => (value true j id t : ℂ) := total_diag true j id
  rw [ht, polarized, projection_physical, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
  congr 1
  funext t
  simp only [Pi.smul_apply, smul_eq_mul]
  split
  · rename_i h
    have he : value true j id t = 2 := by
      cases j
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    simp [he]
  · simp

theorem projection_le {P Q : Chain.Space L} (hp : star P = P) (hp2 : P*P=P)
    (hq : star Q = Q) (hq2 : Q*Q=Q) (h : Q*P=P) : P ≤ Q := by
  have h' : P*Q=P := by simpa only [star_mul, hq, hp] using congrArg star h
  have hm : star (Q-P) * (Q-P) = Q-P := by
    rw [star_sub, hq, hp, sub_mul, mul_sub, mul_sub, hq2, h, h', hp2, sub_self, sub_zero]
  exact sub_nonneg.mp (hm ▸ star_mul_self_nonneg (Q-P))

theorem gibbs_mono {A X Y : Chain.Space L} (β : ℝ) (hA : star A = A) (h : X ≤ Y) :
    (gibbs β A X).re ≤ (gibbs β A Y).re := by
  apply le_of_mul_le_mul_right _ (partition_re_pos hA β)
  rw [gibbs_re_mul_partition β hA, gibbs_re_mul_partition β hA]
  have he := (Complex.nonneg_iff.mp (trace_mul_nonneg_of_posSemidef
    (boltzmann_posDef hA β).posSemidef (Matrix.le_iff.mp h))).1
  rwa [mul_sub, Matrix.trace_sub, Complex.sub_re, sub_nonneg] at he

theorem two_site_label : ∃ t : Edge.Conf 2, label true true id t = target j := by
  cases j
  · refine ⟨{(0,.up),(1,.up)}, ?_⟩
    decide
  · refine ⟨{(0,.up),(1,.up),(0,.down),(1,.down)}, ?_⟩
    decide

def twoSiteWeight (p : Model) := (weight true true 2 p.β p.U p.μ p.h (target j)).re

theorem twoSiteWeight_pos (p : Model) : 0 < twoSiteWeight j p := by
  let A := Chain.H 2 p.U p.μ p.h
  have hA : star A = A := (car_chain 2).hamiltonian_selfAdjoint _ _ _ _ _
  obtain ⟨t, ht⟩ := two_site_label j
  have hp := boltzmann_posDef hA p.β
  change 0 < (gibbs p.β A (projection true true annihilator (target j))).re
  apply pos_of_mul_pos_left _ (partition_re_pos hA p.β).le
  rw [gibbs_re_mul_partition p.β hA, projection_physical, Matrix.trace, Complex.re_sum]
  apply Finset.sum_pos'
  · intro r _
    rw [Matrix.diag_apply, Matrix.mul_diagonal]
    split
    · rw [mul_one]
      exact (Complex.pos_iff.mp (hp.diag_pos (i := r))).1.le
    · simp
  · refine ⟨t, Finset.mem_univ _, ?_⟩
    rw [Matrix.diag_apply, Matrix.mul_diagonal, ite_eq_left ht, mul_one]
    exact (Complex.pos_iff.mp hp.diag_pos).1

end Hubbard.Sector
