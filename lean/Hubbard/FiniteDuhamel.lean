module

public import Hubbard.FiniteKMS
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Finite-volume Duhamel product

The finite-volume version of the imaginary-time product is a literal interval
integral of the matrix Gibbs functional.  The algebraic identities below make
the endpoint KMS relation and unitary covariance available without passing to
an infinite-volume state.
-/

@[expose] public section
noncomputable section

open NormedSpace Unitary MeasureTheory intervalIntegral
open scoped ComplexOrder Matrix
namespace Hubbard
namespace Thermal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The normalized finite-volume Duhamel product. -/
def duhamel (β : ℝ) (K X Y : Matrix n n ℂ) : ℂ :=
  (β : ℂ)⁻¹ * ∫ u in (0 : ℝ)..β, gibbs β K (Y * imaginaryEvolve u K X)

@[simp] lemma duhamel_zero (K X Y : Matrix n n ℂ) : duhamel 0 K X Y = 0 := by
  simp [duhamel]

lemma duhamel_integrand_zero (β : ℝ) (K X Y : Matrix n n ℂ) :
    gibbs β K (Y * imaginaryEvolve 0 K X) = gibbs β K (Y * X) := by
  simp [imaginaryEvolve_zero]

lemma duhamel_integrand_beta (β : ℝ) (K X Y : Matrix n n ℂ) :
    gibbs β K (Y * imaginaryEvolve β K X) = gibbs β K (X * Y) := by
  exact (gibbs_kms β K X Y).symm

variable (u : unitary (Matrix n n ℂ))

local notation "Φ" => Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) u

lemma imaginaryEvolve_equivariant (s : ℝ) (K X : Matrix n n ℂ) :
    imaginaryEvolve s (Φ K) (Φ X) = Φ (imaginaryEvolve s K X) := by
  simp only [imaginaryEvolve, ← map_smul, Thermal.exp_equivariant, map_mul]

lemma duhamel_invariant (β : ℝ) (K X Y : Matrix n n ℂ) :
    duhamel β (Φ K) (Φ X) (Φ Y) = duhamel β K X Y := by
  unfold duhamel
  congr 1
  refine intervalIntegral.integral_congr ?_
  intro s hs
  change gibbs β (Φ K) (Φ Y * imaginaryEvolve s (Φ K) (Φ X)) =
    gibbs β K (Y * imaginaryEvolve s K X)
  rw [imaginaryEvolve_equivariant (u := u) s K X, ← map_mul,
    gibbs_invariant u β K (Y * imaginaryEvolve s K X)]

end Thermal

namespace Chain

open Fock Thermal

/-- The normalized finite-volume Duhamel product of the total current. -/
def currentDuhamel (L : ℕ) (q : Channel) (β U μ h : ℝ) : ℂ :=
  Thermal.duhamel β (H L U μ h) (J L q) (J L q)

theorem currentDuhamel_shiba (L : ℕ) (β U μ h : ℝ) :
    currentDuhamel L .spin β U μ h =
      currentDuhamel L .charge β (-U) h μ := by
  obtain ⟨u, hu, _, _, hj⟩ :=
    (car_chain L).shiba_conjugacy parity (openBonds L) open_colouring
  let Φ := Unitary.conjStarAlgAut ℂ (Matrix (Finset (Fin L × Spin))
    (Finset (Fin L × Spin)) ℂ) u
  have hK : Φ (H L U μ h) = H L (-U) h μ := hu U μ h
  have hJ : Φ (J L .spin) = J L .charge := by
    unfold J
    rw [map_sum]
    exact Finset.sum_congr rfl hj
  have hd := Thermal.duhamel_invariant u β (H L U μ h) (J L .spin) (J L .spin)
  change Thermal.duhamel β (H L U μ h) (J L .spin) (J L .spin) =
    Thermal.duhamel β (H L (-U) h μ) (J L .charge) (J L .charge)
  rw [hK, hJ] at hd
  exact hd.symm

end Chain
end Hubbard
