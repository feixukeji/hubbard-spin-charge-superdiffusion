module

public import Hubbard.Chain
public import Hubbard.Implement
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Finite-temperature spin–charge duality

Conjugacy holds for the actual matrix exponentials in both the thermal
weight and the real-time dynamics. Both the partition function and the
numerator of each two-point function are trace invariant.
-/

@[expose] public section
noncomputable section

open NormedSpace Unitary
open scoped ComplexOrder Matrix
namespace Hubbard

theorem CAR.hamiltonian_selfAdjoint {ι A : Type*} [Ring A] [StarRing A]
    [Algebra ℂ A] [StarModule ℂ A] {c : ι → Spin → A} (hc : CAR c)
    (sites : Finset ι) (bonds : Finset (ι × ι)) (U μ h : ℝ) :
    star (hamiltonian c sites bonds U μ h) = hamiltonian c sites bonds U μ h := by
  classical
  have hn (z : ι) (s : Spin) : star (num c z s) = num c z s := by
    simp only [num, hop, star_mul, star_star]
  have hv (z : ι) : star (interaction c z) = interaction c z := by
    have hcomm : Commute (num c z .up) (num c z .down) := by
      rw [commute_iff_lie_eq]
      exact (hc.num_hop z .up z z .down).trans (sub_self _)
    simp only [interaction, star_mul, star_sub, hn, star_smul, star_one, star_div₀, star_ofNat]
    simp only [sub_mul, mul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one,
      hcomm.eq]
    module
  have hb (x y : ι) : star (bond c x y) = bond c x y := by
    simp only [bond, hop, star_add, star_mul, star_star]
    abel
  simp only [hamiltonian, star_sub, star_add, star_neg, star_smul, star_sum, hb, hv, charge,
    spinZ, hn, star_one, star_mul, star_div₀, star_ofNat, Complex.star_def, Complex.conj_ofReal]
  simp [mul_comm]

namespace Thermal
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Finite-box Gibbs weight. -/
def boltzmann (β : ℝ) (K : Matrix n n ℂ) := exp ((-(β : ℂ)) • K)

def partition (β : ℝ) (K : Matrix n n ℂ) := Matrix.trace (boltzmann β K)

def gibbs (β : ℝ) (K X : Matrix n n ℂ) := Matrix.trace (boltzmann β K * X) / partition β K

def evolve (t : ℝ) (K X : Matrix n n ℂ) :=
  exp ((Complex.I * (t : ℂ)) • K) * X * exp ((-Complex.I * (t : ℂ)) • K)

def corr (β t : ℝ) (K X Y : Matrix n n ℂ) : ℂ := gibbs β K (X * evolve t K Y)

/-- The denominator in the Gibbs quotient cannot vanish. -/
theorem partition_ne_zero [Nonempty n] {K : Matrix n n ℂ} (hK : star K = K) (β : ℝ) :
    partition β K ≠ 0 := by
  let B := (-(β : ℂ) / 2) • K
  have hs : star B = B := by
    unfold B
    rw [star_smul, hK]
    simp
  have eq : boltzmann β K = (exp B)ᴴ * exp B := by
    have hh : B + B = (-(β : ℂ)) • K := by unfold B; module
    rw [boltzmann, ← hh, Matrix.exp_add_of_commute B B (Commute.refl _),
      ← Matrix.exp_conjTranspose, show Bᴴ = B from hs]
  rw [partition, eq, Ne, Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  exact (Matrix.isUnit_exp B).ne_zero

variable (u : unitary (Matrix n n ℂ))

local notation "Φ" => conjStarAlgAut ℂ (Matrix n n ℂ) u

lemma trace_invariant (X : Matrix n n ℂ) : Matrix.trace (Φ X) = Matrix.trace X := by
  rw [conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

lemma exp_equivariant (X : Matrix n n ℂ) : exp (Φ X) = Φ (exp X) :=
  Matrix.exp_units_conj (Unitary.toUnits u) X

lemma boltzmann_equivariant (β : ℝ) (K : Matrix n n ℂ) :
    boltzmann β (Φ K) = Φ (boltzmann β K) := by
  rw [boltzmann, boltzmann, ← map_smul, exp_equivariant]

lemma partition_invariant (β : ℝ) (K : Matrix n n ℂ) :
    partition β (Φ K) = partition β K := by
  rw [partition, partition, boltzmann_equivariant, trace_invariant]

lemma gibbs_invariant (β : ℝ) (K X : Matrix n n ℂ) :
    gibbs β (Φ K) (Φ X) = gibbs β K X := by
  rw [gibbs, gibbs, partition_invariant, boltzmann_equivariant, ← map_mul, trace_invariant]

lemma evolve_equivariant (t : ℝ) (K X : Matrix n n ℂ) :
    evolve t (Φ K) (Φ X) = Φ (evolve t K X) := by
  simp only [evolve, ← map_smul, exp_equivariant, map_mul]

theorem corr_invariant (β t : ℝ) (K X Y : Matrix n n ℂ) :
    corr β t (Φ K) (Φ X) (Φ Y) = corr β t K X Y := by
  rw [corr, corr, evolve_equivariant, ← map_mul, gibbs_invariant]

end Thermal

namespace Chain
open Thermal Fock

variable {L : ℕ}

theorem partition_ne_zero (L : ℕ) (β U μ h : ℝ) :
    partition β (H L U μ h) ≠ 0 :=
  Thermal.partition_ne_zero ((car_chain L).hamiltonian_selfAdjoint _ _ _ _ _) β

theorem partition_shiba (L : ℕ) (β U μ h : ℝ) :
    partition β (H L U μ h) = partition β (H L (-U) h μ) := by
  obtain ⟨u, hu, _⟩ := (car_chain L).shiba_conjugacy parity (openBonds L) open_colouring
  have hu' : conjStarAlgAut ℂ _ u (H L U μ h) = H L (-U) h μ := hu U μ h
  rw [← hu', partition_invariant]

/-- The full complex spin and charge two-point functions are equal after the
parameter swap, prior to taking real parts or subtracting the static term. -/
theorem corr_shiba (x y : Fin L) (β t U μ h : ℝ) :
    corr β t (H L U μ h) (spinZ annihilator x) (spinZ annihilator y) =
    corr β t (H L (-U) h μ) (charge annihilator x) (charge annihilator y) := by
  obtain ⟨u, hu, hs, _⟩ := (car_chain L).shiba_conjugacy parity (openBonds L) open_colouring
  have hu' : conjStarAlgAut ℂ _ u (H L U μ h) = H L (-U) h μ := hu U μ h
  rw [← hu', ← hs x, ← hs y, corr_invariant]

/-- The finite open-chain version of (1.2), centred at the site z. -/
def moment (q : Channel) (z : Fin L) (β t U μ h : ℝ) : ℝ :=
  ∑ x : Fin L, ((x.val : ℝ) - z.val)^2 *
    (corr β t (H L U μ h) (density annihilator q z) (density annihilator q x) -
     corr β 0 (H L U μ h) (density annihilator q z) (density annihilator q x)).re

theorem moment_shiba (z : Fin L) (β t U μ h : ℝ) :
    moment .spin z β t U μ h = moment .charge z β t (-U) h μ := by
  unfold moment
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [density, corr_shiba]

/-- Total current correlations transform with the same unitary. -/
theorem current_corr_shiba (L : ℕ) (β t U μ h : ℝ) :
    corr β t (H L U μ h) (J L .spin) (J L .spin) =
      corr β t (H L (-U) h μ) (J L .charge) (J L .charge) := by
  obtain ⟨u, hu, _, _, hj⟩ := (car_chain L).shiba_conjugacy parity (openBonds L) open_colouring
  have hu' : conjStarAlgAut ℂ _ u (H L U μ h) = H L (-U) h μ := hu U μ h
  have hj' : conjStarAlgAut ℂ _ u (J L .spin) = J L .charge := by
    rw [J, J, map_sum]
    exact Finset.sum_congr rfl hj
  rw [← hu', ← hj', corr_invariant]

end Chain
end Hubbard
