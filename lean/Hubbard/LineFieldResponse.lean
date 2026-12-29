module

public import Hubbard.LineVariance
public import Hubbard.CorrelationDynamics
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Static response of the open Hubbard chain

The perturbation is minus the field times the extensive density in units a.
Conservation makes the two exponentials commute. We differentiate the
normalized matrix trace at finite length and then take the full sequence
of derivatives, for both bulk and spatially averaged measurements.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
open Fock Thermal
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Model) (q : Channel) (a : ℝ) {L : ℕ}

theorem openDensity_commutes (L : ℕ) :
    Commute (Chain.H L p.U p.μ p.h) (openDensity q L) := by
  rw [commute_iff_lie_eq]
  exact (smul_eq_zero.mp ((car_chain L).total_conservation q (Chain.openBonds L)
    p.U p.μ p.h)).resolve_left Complex.I_ne_zero

/-- The field f couples to a times the sum of the site densities. -/
def fieldHamiltonian (L : ℕ) (f : ℝ) : Chain.Space L :=
  Chain.H L p.U p.μ p.h - ((f:ℂ) * a) • openDensity q L

@[simp] theorem fieldHamiltonian_zero (L : ℕ) :
    fieldHamiltonian p q a L 0 = Chain.H L p.U p.μ p.h := by
  simp [fieldHamiltonian]

theorem field_boltzmann (L : ℕ) (f : ℝ) :
    boltzmann p.β (fieldHamiltonian p q a L f) =
      exp (f • (((p.β:ℂ) * a) • openDensity q L)) *
        boltzmann p.β (Chain.H L p.U p.μ p.h) := by
  have hc := ((openDensity_commutes p q L).symm.smul_left ((p.β:ℂ) * a)).smul_left f
  rw [boltzmann, boltzmann, ← Matrix.exp_add_of_commute _ _ (hc.smul_right _)]
  congr 1
  rw [fieldHamiltonian, smul_sub, sub_eq_add_neg, add_comm]
  congr 1
  ext i k
  simp only [Matrix.smul_apply, Matrix.neg_apply, Complex.real_smul, smul_eq_mul]
  ring

theorem field_boltzmann_derivative (L : ℕ) :
    HasDerivAt (fun f => boltzmann p.β (fieldHamiltonian p q a L f))
      ((((p.β:ℂ) * a) • openDensity q L) * boltzmann p.β (Chain.H L p.U p.μ p.h)) 0 := by
  simp_rw [field_boltzmann]
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ)
    (((p.β:ℂ) * a) • openDensity q L) 0).mul_const (boltzmann p.β (Chain.H L p.U p.μ p.h))
  simpa only [zero_smul, exp_zero, one_mul] using h

/-- Fluctuation response for an arbitrary observable, without assuming
that the observable commutes with the Hamiltonian or the conserved charge. -/
theorem field_gibbs_derivative (X : Chain.Space L) :
    HasDerivAt (fun f => gibbs p.β (fieldHamiltonian p q a L f) X)
      ((p.β:ℂ) * a * openCov p X (openDensity q L)) 0 := by
  have hw := field_boltzmann_derivative p q a L
  have hn := hasDerivAt_trace 0 (hw.mul_const X)
  have hd := hasDerivAt_trace 0 hw
  have hz := Chain.partition_ne_zero L p.β p.U p.μ p.h
  have hz' : (boltzmann p.β (fieldHamiltonian p q a L 0)).trace ≠ 0 := by
    rw [fieldHamiltonian_zero]
    exact hz
  refine (hn.fun_div hd hz').congr_deriv ?_
  simp only [fieldHamiltonian_zero, openCov, openExpect, gibbs, partition, smul_mul_assoc,
    Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.mul_assoc (openDensity _ _), Matrix.trace_mul_comm (openDensity _ _),
    Matrix.trace_mul_comm (openDensity _ _), Matrix.mul_assoc]
  unfold partition at hz
  field_simp

def fieldMean (X : Chain.Space L) (f : ℝ) :=
  a * (gibbs p.β (fieldHamiltonian p q a L f) X).re

theorem fieldMean_derivative (X : Chain.Space L) :
    HasDerivAt (fieldMean p q a X) (p.β * a^2 * (openCov p X (openDensity q L)).re) 0 := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (field_gibbs_derivative p q a X)
  refine (h.const_mul a).congr_deriv ?_
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- The thermodynamic limit of the central density derivative. -/
theorem middleField_limit :
    Tendsto (fun n => deriv (fieldMean p q a (density annihilator q (middleSite n))) 0)
      atTop (𝓝 (thermalSusceptibility p q a)) := by
  refine ((middleRow_limit p q).const_mul (p.β * a^2)).congr fun n => ?_
  exact (fieldMean_derivative p q a _).deriv.symm

/-- The derivative of the mean total density per unit length. -/
theorem averageField_derivative (L : ℕ) :
    HasDerivAt (fun f => fieldMean p q a (openDensity q L) f / L)
      (p.β * a^2 * (openVariance p q L / L)) 0 := by
  rw [openVariance, ← mul_div_assoc]
  exact (fieldMean_derivative p q a (openDensity q L)).div_const _

theorem averageField_limit :
    Tendsto (fun L : ℕ => deriv (fun f => fieldMean p q a (openDensity q L) f / L) 0)
      atTop (𝓝 (thermalSusceptibility p q a)) := by
  refine ((openVariance_limit p q).const_mul (p.β * a^2)).congr fun L => ?_
  exact (averageField_derivative p q a L).deriv.symm

end Hubbard.Line
