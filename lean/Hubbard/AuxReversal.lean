module

public import Hubbard.AuxReversalDegree
public import Hubbard.AuxReversalLocal

/-!
# The fourth-order residual has zero expectation on the physical ring

Composing auxiliary time reversal with physical adjoint reflection removes
the exchange of auxiliary indices. Each resulting entry has the original
expectation, whereas time parity and Hermiticity give its negative.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxReversal
open Fock AuxConvolution AuxHermitian

variable {L : ℕ} (p : Line.Model)

theorem theta_reflect_apply (X : Block L) (i j : Fin 2) :
    theta (reflect X) i j = time (star (X i j)) := by
  fin_cases i <;> fin_cases j <;> simp [theta_apply, reflect]

theorem expect_zero_of_odd (hh : p.h = 0) {X : Block L}
    (hf : reflect X = X) (ht : theta X = -X) (i j : Fin 2) :
    Line.ringExpect p (X i j) = 0 := by
  have h := time_expect_star p hh (X i j)
  rw [← theta_reflect_apply, hf, ht, Matrix.neg_apply, Line.ringExpect,
    Thermal.gibbs, mul_neg, Matrix.trace_neg, neg_div] at h
  exact neg_eq_self.mp h

/-- Every entry of the actual fourth-order interval residual is centred,
including empty intervals and the complete ring. -/
theorem residual_expect_zero (hh : p.h = 0) (_hL : 0 < L) {l r : ℕ}
    (_hl : l ≤ r) (_hr : r ≤ L) (i j : Fin 2) :
    Line.ringExpect p (residual (L := L) annihilator p.U p.μ l r 4 i j) = 0 := by
  apply expect_zero_of_odd p hh (residual_fixed annihilator p.U p.μ (car_chain L) l r 4).fixed
  simpa only [show (-1 : ℂ)^(4+1) = -1 by norm_num, neg_one_smul] using
    graded_residual (L := L) p.U p.μ l r 4

end Hubbard.AuxReversal
