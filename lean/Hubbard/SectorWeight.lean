module

public import Hubbard.EdgePartition
public import Hubbard.TraceBound
public import Hubbard.FiniteGreenKubo

/-!
# Partition functions restricted to a conserved sector

The same penalty on the orthogonal complement of the sector is added to
both matrices. Sending the penalty to infinity gives the perturbation
bound even if the sector is empty. No simultaneous diagonalization of the
Hamiltonians is used.
-/

@[expose] public section
noncomputable section

open NormedSpace Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Hubbard.Sector
open Thermal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A B P : Matrix ι ι ℂ} {β C : ℝ}

private theorem penalty (hPP : P * P = P) (hc : Commute A P) (t : ℝ) :
    (exp (t • (1-P) + A)).trace.re =
      (exp A * P).trace.re + Real.exp t * (exp A * (1-P)).trace.re := by
  have h1 : SemiconjBy P A (t • (1-P) + A) := by
    rw [SemiconjBy, add_mul, smul_mul_assoc, sub_mul, one_mul, hPP,
      sub_self, smul_zero, zero_add, hc.eq]
  have h2 : SemiconjBy (1-P) (algebraMap ℝ (Matrix ι ι ℂ) t + A) (t • (1-P) + A) := by
    rw [SemiconjBy, Algebra.algebraMap_eq_smul_one, mul_add, mul_smul_comm,
      mul_one, add_mul, smul_mul_assoc, sub_mul 1 P (1-P), one_mul,
      mul_sub P 1 P, mul_one, hPP, sub_self, sub_zero, sub_mul, one_mul,
      mul_sub A, mul_one, hc.eq]
  let _ : NormedAlgebra ℚ (Matrix ι ι ℂ) := .restrictScalars ℚ ℂ _
  have he : exp (t • (1-P) + A) =
      P * exp A + (1-P) * exp (algebraMap ℝ (Matrix ι ι ℂ) t + A) := by
    rw [h1.exp_right.eq, h2.exp_right.eq, ← mul_add, add_sub_cancel, mul_one]
  rw [he, Edge.exp_shift, mul_smul_comm, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_mul_comm P, Matrix.trace_mul_comm (1-P), Complex.add_re,
    Complex.smul_re, smul_eq_mul]

private theorem penalty_limit (hPP : P * P = P) (hc : Commute A P) :
    Tendsto (fun t : ℝ => (exp (t • (1-P) + A)).trace.re)
      atBot (𝓝 (exp A * P).trace.re) := by
  simp_rw [penalty hPP hc]
  simpa only [zero_mul, add_zero] using
    (tendsto_const_nhds (x := (exp A * P).trace.re)).add
      (Real.tendsto_exp_atBot.mul_const (exp A * (1-P)).trace.re)

variable [Nonempty ι]

theorem trace_exp_perturbation (hP : star P = P) (hPP : P * P = P)
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hcA : Commute A P) (hcB : Commute B P) (h : ‖A-B‖ ≤ C) :
    Real.exp (-C) * (exp A * P).trace.re ≤ (exp B * P).trace.re := by
  apply le_of_tendsto_of_tendsto'
    ((penalty_limit hPP hcA).const_mul (Real.exp (-C))) (penalty_limit hPP hcB)
  intro t
  have hs : IsSelfAdjoint (t • (1-P)) := by simp [IsSelfAdjoint, hP]
  apply Edge.trace_exp_perturbation (hs.add hA) (hs.add hB)
  simpa only [add_sub_add_left_eq_sub] using h

/-- Perturbation bound for the partition function in a conserved sector. -/
theorem partition_perturbation (hβ : 0 ≤ β) (hP : star P = P) (hPP : P * P = P)
    (hA : star A = A) (hB : star B = B)
    (hcA : Commute A P) (hcB : Commute B P) (h : ‖A-B‖ ≤ C) :
    Real.exp (-(β*C)) * (boltzmann β A * P).trace.re ≤ (boltzmann β B * P).trace.re := by
  rw [boltzmann, boltzmann, ← Complex.ofReal_neg, Complex.coe_smul, Complex.coe_smul]
  refine trace_exp_perturbation hP hPP ?_ ?_ (hcA.smul_left _) (hcB.smul_left _) ?_
  · simp [IsSelfAdjoint, hA]
  · simp [IsSelfAdjoint, hB]
  · rw [← smul_sub, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left h hβ

omit [Nonempty ι] in
theorem gibbs_projection_nonneg (β : ℝ) (hA : star A = A) (hP : star P = P)
    (hPP : P * P = P) : 0 ≤ gibbs β A P := by
  have hp : 0 ≤ P := by simpa only [hP, hPP] using star_mul_self_nonneg P
  exact div_nonneg (trace_mul_nonneg_of_posSemidef (boltzmann_posDef hA β).posSemidef
    (Matrix.nonneg_iff_posSemidef.mp hp)) (boltzmann_posDef hA β).posSemidef.trace_nonneg

theorem gibbs_re_mul_partition (β : ℝ) (hA : star A = A) (X : Matrix ι ι ℂ) :
    (gibbs β A X).re * (partition β A).re = (boltzmann β A * X).trace.re := by
  have h := congrArg Complex.re (div_mul_cancel₀ (boltzmann β A * X).trace
    (partition_ne_zero hA β))
  simpa [gibbs, Complex.mul_re, partition_real hA β] using h

/-- A lower bound on the probability of a sector after restoring the bonds. -/
theorem gibbs_perturbation (hβ : 0 ≤ β) (hP : star P = P) (hPP : P * P = P)
    (hA : star A = A) (hB : star B = B)
    (hcA : Commute A P) (hcB : Commute B P) (h : ‖A-B‖ ≤ C) :
    Real.exp (-(2*β*C)) * (gibbs β A P).re ≤ (gibbs β B P).re := by
  have hn := (Complex.nonneg_iff.mp (gibbs_projection_nonneg β hA hP hPP)).1
  have ht := Edge.partition_perturbation hβ hB hA ((norm_sub_rev B A).le.trans h)
  have hs := partition_perturbation hβ hP hPP hA hB hcA hcB h
  rw [← gibbs_re_mul_partition β hA, ← gibbs_re_mul_partition β hB] at hs
  apply le_of_mul_le_mul_right _ (partition_re_pos hB β)
  rw [show -(2*β*C) = -(β*C) + -(β*C) by ring, Real.exp_add]
  apply le_trans _ hs
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg (Real.exp_pos (-(β*C))).le hn)]

end Hubbard.Sector
