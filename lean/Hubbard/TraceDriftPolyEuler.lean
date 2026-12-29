module

public import Hubbard.TraceSystem
public import Mathlib.LinearAlgebra.Lagrange

/-!
# Dependence of the finite Euler product on the drift parameter

One power of the parameter costs two levels of the counter. This bound
is preserved by ordered matrix multiplication because the factors vanish
on every strictly decreasing transition.
-/

@[expose] public section
noncomputable section
namespace Hubbard.TraceSystem
open Line RingSeries TraceBrownian TraceReplica
open Polynomial (C)

variable {K : ℕ}

/-- The affine dependence of a single counter step, before evaluation. -/
def driftStepPoly (K N : ℕ) (z : Fin 3 → ℝ) : Matrix (Level K) (Level K) (Polynomial ℂ) :=
  Matrix.of fun x y =>
    C (step (D K false 0) (noise K false) N z x y) +
      C (if x.1.val + 2 = y.1.val then (N:ℂ)⁻¹ * Insertion.e .z x.2 y.2 else 0) *
        Polynomial.X

theorem eval_driftStepPoly (N : ℕ) (z : Fin 3 → ℝ) (x y : Level K) (ξ : ℝ) :
    (driftStepPoly K N z x y).eval (ξ:ℂ) = step (D K false ξ) (noise K false) N z x y := by
  simp only [driftStepPoly, Matrix.of_apply, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  by_cases h : x.1.val + 2 = y.1.val
  · simp [step, D, affine, driftBlock, h, Matrix.smul_apply]
    ring
  · simp [step, D, affine, h]

/-- Triangularity and the degree budget for a counter matrix. -/
structure DriftGraded (A : Matrix (Level K) (Level K) (Polynomial ℂ)) : Prop where
  down : ∀ x y, y.1 < x.1 → A x y = 0
  degree : ∀ x y, (A x y).natDegree ≤ (y.1.val - x.1.val) / 2

theorem driftStepPoly_graded (K N : ℕ) (z : Fin 3 → ℝ) :
    DriftGraded (driftStepPoly K N z) where
  down x y h := by
    have hne : x ≠ y := fun e => (ne_of_lt h) (congrArg Prod.fst e.symm)
    have h₁ : x.1.val + 1 ≠ y.1.val := by omega
    have h₂ : x.1.val + 2 ≠ y.1.val := by omega
    simp [driftStepPoly, step, affine, D, noise, h₁, h₂, Matrix.one_apply, hne]
  degree x y := by
    by_cases h : x.1.val + 2 = y.1.val
    · rw [driftStepPoly, Matrix.of_apply]
      refine (Polynomial.natDegree_add_le ..).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X]
      omega
    · simp [driftStepPoly, h]

namespace DriftGraded

theorem one (K : ℕ) : DriftGraded (1 : Matrix (Level K) (Level K) (Polynomial ℂ)) where
  down x y h := Matrix.one_apply_ne (fun e => (ne_of_lt h) (congrArg Prod.fst e.symm))
  degree x y := by
    rw [Matrix.one_apply]
    split <;> simp

theorem mul {A B : Matrix (Level K) (Level K) (Polynomial ℂ)}
    (ha : DriftGraded A) (hb : DriftGraded B) : DriftGraded (A * B) where
  down x y h := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    rcases lt_or_ge u.1 x.1 with hu | hu
    · rw [ha.down x u hu, zero_mul]
    · rw [hb.down u y (h.trans_le hu), mul_zero]
  degree x y := by
    rw [Matrix.mul_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u _ => ?_
    rcases lt_or_ge u.1 x.1 with hu | hu
    · simp [ha.down x u hu]
    rcases lt_or_ge y.1 u.1 with hv | hv
    · simp [hb.down u y hv]
    refine Polynomial.natDegree_mul_le.trans
      ((add_le_add (ha.degree x u) (hb.degree u y)).trans ?_)
    omega

theorem prod {l : List (Matrix (Level K) (Level K) (Polynomial ℂ))}
    (h : ∀ A ∈ l, DriftGraded A) : DriftGraded l.prod := by
  induction l with
  | nil => exact one K
  | cons A l ih =>
    rw [List.prod_cons]
    exact (h A List.mem_cons_self).mul (ih fun B hB => h B (List.mem_cons_of_mem _ hB))

end DriftGraded

/-- The full Euler product with polynomial entries, in the original product order. -/
def eulerPoly (K N : ℕ) (ω : Ω) : Matrix (Level K) (Level K) (Polynomial ℂ) :=
  (List.ofFn fun t => driftStepPoly K N (inc N t ω)).prod

theorem eulerPoly_graded (K N : ℕ) (ω : Ω) : DriftGraded (eulerPoly K N ω) := by
  refine DriftGraded.prod fun A hA => ?_
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hA
  exact driftStepPoly_graded _ _ _

theorem natDegree_eulerPoly (N : ℕ) (ω : Ω) (x y : Level K) :
    (eulerPoly K N ω x y).natDegree ≤ (y.1.val - x.1.val) / 2 :=
  (eulerPoly_graded K N ω).degree x y

theorem eval_eulerPoly (N : ℕ) (ω : Ω) (x y : Level K) (ξ : ℝ) :
    (eulerPoly K N ω x y).eval (ξ:ℂ) = E (D K false ξ) (noise K false) N ω x y := by
  have hs (z : Fin 3 → ℝ) :
      (Polynomial.evalRingHom (ξ:ℂ)).mapMatrix (driftStepPoly K N z) =
        step (D K false ξ) (noise K false) N z :=
    Matrix.ext fun u v => eval_driftStepPoly N z u v ξ
  have h := map_list_prod (Polynomial.evalRingHom (ξ:ℂ)).mapMatrix
    (List.ofFn fun t => driftStepPoly K N (inc N t ω))
  simp only [List.map_ofFn, Function.comp_def, hs] at h
  exact congrArg (fun A => A x y) h

theorem E_down (N : ℕ) (ω : Ω) (x y : Level K) (h : y.1 < x.1) (ξ : ℝ) :
    E (D K false ξ) (noise K false) N ω x y = 0 := by
  rw [← eval_eulerPoly, (eulerPoly_graded K N ω).down x y h, Polynomial.eval_zero]

theorem E_polynomial (N : ℕ) (ω : Ω) (x y : Level K) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ y.1.val - x.1.val ∧
      ∀ ξ : ℝ, E (D K false ξ) (noise K false) N ω x y = P.eval (ξ:ℂ) :=
  ⟨eulerPoly K N ω x y, (natDegree_eulerPoly N ω x y).trans (Nat.div_le_self _ _),
    fun ξ => (eval_eulerPoly N ω x y ξ).symm⟩

end Hubbard.TraceSystem
