module

public import Hubbard.EdgeExp
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# The finite-volume partition function under a bounded perturbation

A scalar tangent inequality and continuous functional calculus give
Peierls' inequality on each diagonal entry. Diagonalising just the
smaller matrix then yields monotonicity of the trace exponential.
-/

@[expose] public section
noncomputable section

open NormedSpace Unitary
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Hubbard.Edge
open Thermal

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem diag_mono (h : A ≤ B) (i : ι) : (A i i).re ≤ (B i i).re := by
  have hp := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).diag_nonneg (i := i))).1
  rwa [Matrix.sub_apply, Complex.sub_re, sub_nonneg] at hp

theorem exp_shift (t : ℝ) (A : Matrix ι ι ℂ) :
    exp (algebraMap ℝ (Matrix ι ι ℂ) t + A) = Real.exp t • exp A := by
  have hc : Commute (algebraMap ℝ (Matrix ι ι ℂ) t) A := Algebra.commutes _ _
  rw [Matrix.exp_add_of_commute _ _ hc,
    ← map_exp (algebraMap ℝ (Matrix ι ι ℂ)) (continuous_algebraMap _ _),
    ← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem exp_tangent (hA : IsSelfAdjoint A) : A + 1 ≤ exp A := by
  have h := (cfc_le_iff (fun x : ℝ => x+1) Real.exp A).mpr (fun x _ => Real.add_one_le_exp x)
  rwa [cfc_add A (fun x : ℝ => x) (fun _ => 1), cfc_id' ℝ A hA,
    cfc_const_one ℝ A hA, CFC.real_exp_eq_normedSpace_exp hA] at h

theorem exp_diag_le (hA : IsSelfAdjoint A) (i : ι) :
    Real.exp (A i i).re ≤ (exp A i i).re := by
  have hs : IsSelfAdjoint (algebraMap ℝ (Matrix ι ι ℂ) (-(A i i).re) + A) :=
    (IsSelfAdjoint.algebraMap _ (by simp [IsSelfAdjoint])).add hA
  have h := diag_mono (exp_tangent hs) i
  rw [exp_shift, Algebra.algebraMap_eq_smul_one, Matrix.add_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply_eq, Matrix.smul_apply, Complex.add_re,
    Complex.add_re, Complex.one_re, Complex.smul_re, Complex.smul_re, Complex.one_re,
    smul_eq_mul, smul_eq_mul, mul_one, neg_add_cancel, zero_add, Real.exp_neg,
    le_inv_mul_iff₀ (Real.exp_pos _), mul_one] at h
  exact h

theorem trace_exp_mono (hA : IsSelfAdjoint A) (h : A ≤ B) :
    (exp A).trace.re ≤ (exp B).trace.re := by
  have hB : IsSelfAdjoint B := by
    simpa only [sub_add_cancel] using (sub_nonneg.mpr h).isSelfAdjoint.add hA
  have ha : A.IsHermitian := hA
  let u : unitary (Matrix ι ι ℂ) := ha.eigenvectorUnitary
  let Φ := conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u)
  have hm : Φ A ≤ Φ B := by
    simp only [Φ, conjStarAlgAut_star_apply]
    exact star_left_conjugate_le_conjugate h (u : Matrix ι ι ℂ)
  have hd : Φ A = Matrix.diagonal (fun i => (ha.eigenvalues i : ℂ)) :=
    ha.conjStarAlgAut_star_eigenvectorUnitary
  rw [← trace_invariant (star u) (exp A), ← trace_invariant (star u) (exp B),
    ← exp_equivariant, ← exp_equivariant]
  change (exp (Φ A)).trace.re ≤ (exp (Φ B)).trace.re
  rw [Matrix.trace, Matrix.trace, Complex.re_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change (exp (Φ A) i i).re ≤ (exp (Φ B) i i).re
  refine le_trans ?_ ((Real.exp_le_exp.mpr (diag_mono hm i)).trans
    (exp_diag_le (hB.map Φ) i))
  rw [hd, Matrix.exp_diagonal, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
    Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp, Complex.ofReal_re,
    Complex.ofReal_re]

variable [Nonempty ι]

theorem trace_exp_perturbation {C : ℝ} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : ‖A-B‖ ≤ C) : Real.exp (-C) * (exp A).trace.re ≤ (exp B).trace.re := by
  have hh : A-B ≤ algebraMap ℝ (Matrix ι ι ℂ) C :=
    le_algebraMap_of_spectrum_le (fun z hz => (le_abs_self z).trans
      (by rw [← Real.norm_eq_abs]; exact (spectrum.norm_le_norm_of_mem hz).trans h)) (hA.sub hB)
  have hl : algebraMap ℝ (Matrix ι ι ℂ) (-C) + A ≤ B := by
    rw [map_neg, neg_add_eq_sub]
    exact sub_le_iff_le_add'.mpr (sub_le_iff_le_add.mp hh)
  have hs : IsSelfAdjoint (algebraMap ℝ (Matrix ι ι ℂ) (-C) + A) :=
    (IsSelfAdjoint.algebraMap _ (by simp [IsSelfAdjoint])).add hA
  have ht := trace_exp_mono hs hl
  rwa [exp_shift, Matrix.trace_smul, Complex.smul_re, smul_eq_mul] at ht

theorem partition_perturbation {β C : ℝ} (hβ : 0 ≤ β) (hA : star A = A) (hB : star B = B)
    (h : ‖A-B‖ ≤ C) : Real.exp (-(β*C)) * (partition β A).re ≤ (partition β B).re := by
  rw [partition, partition, boltzmann, boltzmann, ← Complex.ofReal_neg,
    Complex.coe_smul, Complex.coe_smul]
  apply trace_exp_perturbation
  · simp [IsSelfAdjoint, hA]
  · simp [IsSelfAdjoint, hB]
  · rw [← smul_sub, norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left h hβ

end Hubbard.Edge

