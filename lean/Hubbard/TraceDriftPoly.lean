module

public import Hubbard.TraceDriftPolyInterp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# Almost sure polynomial dependence on the real drift

We impose almost sure convergence only at the finitely many interpolation
nodes. On that event the Euler polynomials converge under every linear
functional, in particular at every real parameter. Their limits therefore
agree with the entrywise `limUnder` defining the Brownian solution.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
namespace Hubbard.TraceSystem
open RingSeries TraceBrownian TraceReplica

def solutionPoly (K : ℕ) (ω : Ω) (x y : Level K) : Polynomial ℂ :=
  driftInterp K fun i => solution (D K false (driftNode K i)) (noise K false) ω x y

theorem natDegree_solutionPoly (K : ℕ) (ω : Ω) (x y : Level K) :
    (solutionPoly K ω x y).natDegree ≤ K :=
  natDegree_driftInterp _ _

/-- The event depends only on convergence at `0, …, K`. All functionals
and all entries are quantified inside it. -/
theorem ae_tendsto_eulerPoly_linear (K : ℕ) :
    ∀ᵐ ω ∂prob, ∀ x y : Level K, ∀ L : Polynomial ℂ →ₗ[ℂ] ℂ,
      Tendsto (fun n : ℕ => L (eulerPoly K (2^n) ω x y)) atTop
        (𝓝 (L (solutionPoly K ω x y))) := by
  have ht := ae_all_iff.mpr fun i : Fin (K+1) =>
    ae_tendsto_solution (D K false (driftNode K i)) (noise K false)
  filter_upwards [ht] with ω hω
  intro x y L
  refine tendsto_linear_of_nodes K (P := fun n => eulerPoly K (2^n) ω x y)
    (v := fun i => solution (D K false (driftNode K i)) (noise K false) ω x y) ?_ ?_ L
  · intro n
    exact (natDegree_eulerPoly _ _ _ _).trans (by omega)
  · intro i
    simp_rw [eval_eulerPoly]
    exact hω i x y

theorem ae_drift_solution (K : ℕ) :
    ∀ᵐ ω ∂prob, ∀ (x y : Level K) (ξ : ℝ),
      Tendsto (fun n : ℕ => E (D K false ξ) (noise K false) (2^n) ω x y) atTop
        (𝓝 ((solutionPoly K ω x y).eval (ξ:ℂ))) ∧
      solution (D K false ξ) (noise K false) ω x y = (solutionPoly K ω x y).eval (ξ:ℂ) := by
  filter_upwards [ae_tendsto_eulerPoly_linear K] with ω hω
  intro x y ξ
  have ht : Tendsto (fun n : ℕ => E (D K false ξ) (noise K false) (2^n) ω x y) atTop
      (𝓝 ((solutionPoly K ω x y).eval (ξ:ℂ))) := by
    simp_rw [← eval_eulerPoly]
    exact hω x y (Polynomial.leval (ξ:ℂ))
  exact ⟨ht, ht.limUnder_eq⟩

theorem ae_coeff_eq_eval (K : ℕ) :
    ∀ᵐ ω ∂prob, ∀ (q : ℕ) (i j : Fin 2) (ξ : ℝ),
      coeff K false ξ ω q i j =
        (solutionPoly K ω (0,i) (readLevel K q j)).eval (ξ:ℂ) :=
  (ae_drift_solution K).mono fun _ h q i j ξ => (h (0,i) (readLevel K q j) ξ).2

/-- A canonical polynomial chosen directly from the values of the random trace. -/
def XPoly (q : ℕ) (ω : Ω) : Polynomial ℂ :=
  driftInterp q fun i => X q (driftNode q i) ω

theorem natDegree_XPoly (q : ℕ) (ω : Ω) : (XPoly q ω).natDegree ≤ q :=
  natDegree_driftInterp _ _

theorem XPoly_eq_sum (q : ℕ) (ω : Ω) :
    XPoly q ω = ∑ i, solutionPoly q ω (0,i) (readLevel q q i) := by
  unfold XPoly solutionPoly
  rw [← map_sum]
  apply congrArg (driftInterp q)
  funext t
  exact (Finset.sum_apply t univ (fun (i : Fin 2) (u : Fin (q+1)) =>
    coeff q false (driftNode q u) ω q i i)).symm

theorem ae_X_eq_eval (q : ℕ) :
    ∀ᵐ ω ∂prob, ∀ ξ : ℝ, X q ξ ω = (XPoly q ω).eval (ξ:ℂ) := by
  filter_upwards [ae_coeff_eq_eval q] with ω hω
  intro ξ
  rw [X, XPoly_eq_sum, Polynomial.eval_finsetSum]
  exact sum_congr rfl fun i _ => hω q i i ξ

theorem ae_X_polynomial (q : ℕ) :
    ∀ᵐ ω ∂prob, ∃ P : Polynomial ℂ, P.natDegree ≤ q ∧ ∀ ξ : ℝ, X q ξ ω = P.eval (ξ:ℂ) :=
  (ae_X_eq_eval q).mono fun ω h => ⟨XPoly q ω, natDegree_XPoly q ω, h⟩

theorem ae_all_X_eq_eval :
    ∀ᵐ ω ∂prob, ∀ (q : ℕ) (ξ : ℝ), X q ξ ω = (XPoly q ω).eval (ξ:ℂ) :=
  ae_all_iff.mpr ae_X_eq_eval

/-- Real derivatives of a complex polynomial restricted to the real axis. -/
theorem iteratedDeriv_eval_real (P : Polynomial ℂ) (r : ℕ) :
    iteratedDeriv r (fun ξ : ℝ => P.eval (ξ:ℂ)) =
      fun ξ : ℝ => (Polynomial.derivative^[r] P).eval (ξ:ℂ) := by
  induction r with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ r ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext ξ
    exact ((Polynomial.derivative^[r] P).hasDerivAt (ξ:ℂ)).comp_ofReal.deriv

theorem iteratedDeriv_driftInterp (q : ℕ) (u : Fin (q+1) → ℂ) (r : ℕ) (ξ : ℝ) :
    iteratedDeriv r (fun t : ℝ => (driftInterp q u).eval (t:ℂ)) ξ =
      ∑ i, u i * driftDerivativeWeight q r (ξ:ℂ) i := by
  rw [iteratedDeriv_eval_real]
  exact eval_derivative_driftInterp q u r _

/-- Every real drift derivative is a finite linear combination of fixed samples,
on the same event for all orders, levels and drift values. -/
theorem ae_iteratedDeriv_X :
    ∀ᵐ ω ∂prob, ∀ (q r : ℕ) (ξ : ℝ),
      iteratedDeriv r (fun t => X q t ω) ξ =
        ∑ i, X q (driftNode q i) ω * driftDerivativeWeight q r (ξ:ℂ) i := by
  filter_upwards [ae_all_X_eq_eval] with ω hω
  intro q r ξ
  rw [show (fun t => X q t ω) = (fun t : ℝ => (XPoly q ω).eval (t:ℂ)) from funext (hω q)]
  exact iteratedDeriv_driftInterp q (fun i => X q (driftNode q i) ω) r ξ

end Hubbard.TraceSystem
