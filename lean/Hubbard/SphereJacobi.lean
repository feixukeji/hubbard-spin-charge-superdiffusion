module

public import Hubbard.SphereJacobiCompare
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential bounds for angular moments

Centering and weighting the projection moments gives the homogeneous
Jacobi equations. For the tangent moments, adjoining a zero level and
shifting the index gives the same equations. The estimates involve no
upper cutoff on the moment order.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Sphere
open Set

/-- Uniform in the solution, the level, and the time from one onwards. -/
theorem jacobi_bound :
    ∃ C > (0:ℝ), ∀ M : ℕ → ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → M 0 t = 0) →
      (∀ n : ℕ, |M n 0| ≤ (n:ℝ)^2) →
      (∀ (n : ℕ) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (M (n+1)) (((n:ℝ)+1)*((n:ℝ)+2)*(M n t - M (n+1) t)) (Ici 0) t) →
      ∀ (n : ℕ) (t : ℝ), 1 ≤ t → |M n t| ≤ C * Real.exp (-t) :=
  ⟨8 * Real.exp 1, by positivity, fun _ hz hi hd => Jacobi.decay hz hi hd⟩

namespace Jacobi

def projectionError (P : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ((n:ℝ)+1) * P n t - 1

theorem projection_initial (P : ℕ → ℝ → ℝ) (hz : ∀ t, 0 ≤ t → P 0 t = 1)
    (hi : ∀ n, 0 ≤ P n 0 ∧ P n 0 ≤ 1) (n : ℕ) :
    |projectionError P n 0| ≤ (n:ℝ)^2 := by
  cases n with
  | zero => simp [projectionError, hz 0 le_rfl]
  | succ n =>
    have hn : 1 ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
    have hl := mul_nonneg (by positivity : 0 ≤ ((n+1:ℕ):ℝ)+1) (hi (n+1)).1
    have hu := mul_le_of_le_one_right (by positivity : 0 ≤ ((n+1:ℕ):ℝ)+1) (hi (n+1)).2
    rw [projectionError, abs_le]
    constructor <;> nlinarith

theorem projection_evolves (P : ℕ → ℝ → ℝ)
    (hd : ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (P (n+1))
        (((n:ℝ)+1)^2 * P n t - ((n:ℝ)+1)*((n:ℝ)+2)*P (n+1) t) (Ici 0) t) :
    Evolves (projectionError P) := by
  intro n t ht
  refine (((hd n t ht).const_mul (((n+1:ℕ):ℝ)+1)).sub_const 1).congr_deriv ?_
  unfold rate projectionError
  push_cast
  ring

/-- The factor `1/2` ensures that the initial value at level one is at most one. -/
def tangentError (Q : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun t => (((n:ℝ)+1)*((n:ℝ)+2)/2) * Q n t

theorem tangent_initial (Q : ℕ → ℝ → ℝ) (hi : ∀ n, |Q n 0| ≤ 1) (n : ℕ) :
    |tangentError Q n 0| ≤ (n:ℝ)^2 := by
  cases n with
  | zero => simp [tangentError]
  | succ n =>
    rw [tangentError, abs_mul, abs_of_pos (by positivity : 0 < ((n:ℝ)+1)*(n+2)/2),
      Nat.cast_succ]
    refine (mul_le_of_le_one_right (by positivity) (hi n)).trans ?_
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem tangent_evolves (Q : ℕ → ℝ → ℝ)
    (hz : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (Q 0) (-2 * Q 0 t) (Ici 0) t)
    (hd : ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (Q (n+1))
        (((n:ℝ)+1)*((n:ℝ)+2)*Q n t - ((n:ℝ)+2)*((n:ℝ)+3)*Q (n+1) t) (Ici 0) t) :
    Evolves (tangentError Q) := by
  intro n t ht
  cases n with
  | zero =>
    rw [tangentError, tangentError]
    refine ((hz t ht).const_mul _).congr_deriv ?_
    norm_num [rate]
  | succ n =>
    rw [tangentError, tangentError]
    refine ((hd n t ht).const_mul _).congr_deriv ?_
    simp only [rate, Nat.cast_succ]
    ring

end Jacobi

theorem projection_decay (P : ℕ → ℝ → ℝ)
    (hz : ∀ t : ℝ, 0 ≤ t → P 0 t = 1)
    (hi : ∀ n, 0 ≤ P n 0 ∧ P n 0 ≤ 1)
    (hd : ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (P (n+1))
        (((n:ℝ)+1)^2 * P n t - ((n:ℝ)+1)*((n:ℝ)+2)*P (n+1) t) (Ici 0) t)
    (n : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    |P n t - 1/((n:ℝ)+1)| ≤ (8 * Real.exp 1) * Real.exp (-t) / ((n:ℝ)+1) := by
  have h₀ (s : ℝ) (hs : 0 ≤ s) : Jacobi.projectionError P 0 s = 0 := by
    simp [Jacobi.projectionError, hz s hs]
  have h := Jacobi.decay h₀ (Jacobi.projection_initial P hz hi)
    (Jacobi.projection_evolves P hd) n t ht
  have he : P n t - 1/((n:ℝ)+1) = Jacobi.projectionError P n t / ((n:ℝ)+1) := by
    unfold Jacobi.projectionError
    field_simp
  rw [he, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem tangent_decay (Q : ℕ → ℝ → ℝ)
    (hi : ∀ n, |Q n 0| ≤ 1)
    (hz : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (Q 0) (-2 * Q 0 t) (Ici 0) t)
    (hd : ∀ (n : ℕ) (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (Q (n+1))
        (((n:ℝ)+1)*((n:ℝ)+2)*Q n t - ((n:ℝ)+2)*((n:ℝ)+3)*Q (n+1) t) (Ici 0) t)
    (n : ℕ) (t : ℝ) (ht : 1 ≤ t) :
    |Q n t| ≤ (16 * Real.exp 1) * Real.exp (-t) / (((n:ℝ)+1)*((n:ℝ)+2)) := by
  have h := Jacobi.decay (M := Jacobi.tangentError Q) (fun _ _ => rfl)
    (Jacobi.tangent_initial Q hi) (Jacobi.tangent_evolves Q hz hd) (n+1) t ht
  rw [Jacobi.tangentError, abs_mul, abs_of_pos (by positivity : 0 < ((n:ℝ)+1)*(n+2)/2)] at h
  rw [le_div_iff₀ (by positivity)]
  linarith only [h]

theorem jacobi_projection_bound :
    ∃ C > (0:ℝ), ∀ P : ℕ → ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → P 0 t = 1) →
      (∀ n, 0 ≤ P n 0 ∧ P n 0 ≤ 1) →
      (∀ (n : ℕ) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (P (n+1))
          (((n:ℝ)+1)^2 * P n t - ((n:ℝ)+1)*((n:ℝ)+2)*P (n+1) t) (Ici 0) t) →
      ∀ (n : ℕ) (t : ℝ), 1 ≤ t →
        |P n t - 1/((n:ℝ)+1)| ≤ C * Real.exp (-t) / ((n:ℝ)+1) :=
  ⟨8 * Real.exp 1, by positivity, projection_decay⟩

theorem jacobi_tangent_bound :
    ∃ C > (0:ℝ), ∀ Q : ℕ → ℝ → ℝ,
      (∀ n, |Q n 0| ≤ 1) →
      (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (Q 0) (-2 * Q 0 t) (Ici 0) t) →
      (∀ (n : ℕ) (t : ℝ), 0 ≤ t →
        HasDerivWithinAt (Q (n+1))
          (((n:ℝ)+1)*((n:ℝ)+2)*Q n t - ((n:ℝ)+2)*((n:ℝ)+3)*Q (n+1) t) (Ici 0) t) →
      ∀ (n : ℕ) (t : ℝ), 1 ≤ t →
        |Q n t| ≤ C * Real.exp (-t) / (((n:ℝ)+1)*((n:ℝ)+2)) :=
  ⟨16 * Real.exp 1, by positivity, tangent_decay⟩

end Hubbard.Sphere
