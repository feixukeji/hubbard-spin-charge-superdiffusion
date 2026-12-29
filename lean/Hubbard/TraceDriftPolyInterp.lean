module

public import Hubbard.TraceDriftPolyEuler

/-!
# Interpolation of the drift parameter at fixed real nodes

The interpolant is a linear map of the sample values. In particular,
evaluation, coefficient extraction and evaluation of any formal derivative
have fixed weights independent of the path and the mesh.
-/

@[expose] public section
noncomputable section
open Filter Topology Finset
namespace Hubbard.TraceSystem

variable (q : ℕ)

def driftNode (i : Fin (q+1)) : ℝ := i.val

theorem driftNode_injective : Function.Injective (fun i => (driftNode q i : ℂ)) := by
  intro i j h
  apply Fin.ext
  dsimp only [driftNode] at h
  exact_mod_cast h

def driftBasis (i : Fin (q+1)) : Polynomial ℂ :=
  Lagrange.basis univ (fun j => (driftNode q j : ℂ)) i

def driftInterp : (Fin (q+1) → ℂ) →ₗ[ℂ] Polynomial ℂ :=
  Lagrange.interpolate univ (fun i => (driftNode q i : ℂ))

theorem driftInterp_apply (u : Fin (q+1) → ℂ) :
    driftInterp q u = ∑ i, Polynomial.C (u i) * driftBasis q i :=
  Lagrange.interpolate_apply _ _ _

theorem natDegree_driftInterp (u : Fin (q+1) → ℂ) :
    (driftInterp q u).natDegree ≤ q := by
  apply Polynomial.natDegree_le_iff_degree_le.mpr
  simpa only [driftInterp, card_univ, Fintype.card_fin, Nat.add_sub_cancel] using
    Lagrange.degree_interpolate_le (s := univ) u (driftNode_injective q).injOn

theorem driftInterp_at_node (u : Fin (q+1) → ℂ) (i : Fin (q+1)) :
    (driftInterp q u).eval (driftNode q i : ℂ) = u i :=
  Lagrange.eval_interpolate_at_node u (driftNode_injective q).injOn (mem_univ i)

theorem driftInterp_reproduce (P : Polynomial ℂ) (hp : P.natDegree ≤ q) :
    driftInterp q (fun i => P.eval (driftNode q i : ℂ)) = P := by
  symm
  apply Lagrange.eq_interpolate (driftNode_injective q).injOn
  refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
  rw [card_univ, Fintype.card_fin]
  exact_mod_cast Nat.lt_succ_of_le hp

/-- Apply a linear functional to the interpolant using only the node values. -/
theorem driftInterp_linear (u : Fin (q+1) → ℂ) (L : Polynomial ℂ →ₗ[ℂ] ℂ) :
    L (driftInterp q u) = ∑ i, u i * L (driftBasis q i) := by
  simp only [driftInterp_apply, Polynomial.C_mul', map_sum, map_smul, smul_eq_mul]

theorem eval_driftInterp (u : Fin (q+1) → ℂ) (z : ℂ) :
    (driftInterp q u).eval z = ∑ i, u i * (driftBasis q i).eval z :=
  driftInterp_linear q u (Polynomial.leval z)

theorem coeff_driftInterp (u : Fin (q+1) → ℂ) (r : ℕ) :
    (driftInterp q u).coeff r = ∑ i, u i * (driftBasis q i).coeff r :=
  driftInterp_linear q u (Polynomial.lcoeff ℂ r)

def driftDerivativeWeight (r : ℕ) (z : ℂ) (i : Fin (q+1)) : ℂ :=
  (Polynomial.derivative^[r] (driftBasis q i)).eval z

theorem eval_derivative_driftInterp (u : Fin (q+1) → ℂ) (r : ℕ) (z : ℂ) :
    (Polynomial.derivative^[r] (driftInterp q u)).eval z =
      ∑ i, u i * driftDerivativeWeight q r z i := by
  simp only [driftInterp_apply, Polynomial.iterate_derivative_sum,
    Polynomial.iterate_derivative_C_mul, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, driftDerivativeWeight]

theorem tendsto_driftInterp_linear {u : ℕ → Fin (q+1) → ℂ} {v : Fin (q+1) → ℂ}
    (h : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (v i))) (L : Polynomial ℂ →ₗ[ℂ] ℂ) :
    Tendsto (fun n => L (driftInterp q (u n))) atTop (𝓝 (L (driftInterp q v))) := by
  simp_rw [driftInterp_linear]
  exact tendsto_finsetSum univ fun i _ => (h i).mul_const _

/-- Convergence at the `q+1` real nodes determines all linear functionals. -/
theorem tendsto_linear_of_nodes {P : ℕ → Polynomial ℂ} (hp : ∀ n, (P n).natDegree ≤ q)
    {v : Fin (q+1) → ℂ}
    (h : ∀ i, Tendsto (fun n => (P n).eval (driftNode q i : ℂ)) atTop (𝓝 (v i)))
    (L : Polynomial ℂ →ₗ[ℂ] ℂ) :
    Tendsto (fun n => L (P n)) atTop (𝓝 (L (driftInterp q v))) := by
  have ht := tendsto_driftInterp_linear q
    (u := fun n i => (P n).eval (driftNode q i : ℂ)) h L
  simp_rw [fun n => driftInterp_reproduce q (P n) (hp n)] at ht
  exact ht

theorem tendsto_eval_of_nodes {P : ℕ → Polynomial ℂ} (hp : ∀ n, (P n).natDegree ≤ q)
    {v : Fin (q+1) → ℂ}
    (h : ∀ i, Tendsto (fun n => (P n).eval (driftNode q i : ℂ)) atTop (𝓝 (v i))) (z : ℂ) :
    Tendsto (fun n => (P n).eval z) atTop (𝓝 ((driftInterp q v).eval z)) :=
  tendsto_linear_of_nodes q hp h (Polynomial.leval z)

end Hubbard.TraceSystem
