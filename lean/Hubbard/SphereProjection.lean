module

public import Hubbard.SphereEvolution
public import Hubbard.SphereAngleIntegral
import Mathlib.Tactic.Ring

/-!
# Jacobi moments of evolving sphere observables

The power rule closes the projection drift on two adjacent powers.
For the tangent moments the product rule adds the mixed inner product.
All replacements of drift terms are made almost surely at each fixed
time, before differentiating the expectations.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Hubbard.Sphere
open TraceBrownian

variable {ι : Type*} {r : ι → ℝ} {U T : Field ι} {v w : State ι → Direction}

def projectionMoment (r : ι → ℝ) (U : Field ι) (n : ℕ) : ℝ → ℝ :=
  average r (fun x => U x ^ n)

def tangentMoment (r : ι → ℝ) (U T : Field ι) (n : ℕ) : ℝ → ℝ :=
  average r (fun x => T x * U x ^ n)

private theorem projection_power_drift (n : ℕ) (u : ℝ) :
    ((n+1:ℕ):ℝ) * u^(n+1-1) * (1-2*u) +
      ((n+1:ℕ):ℝ) * (((n+1:ℕ):ℝ)-1) / 2 * u^(n+1-2) * (2*u*(1-u)) =
      ((n:ℝ)+1)^2 * u^n - ((n:ℝ)+1)*((n:ℝ)+2) * u^(n+1) := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [Nat.add_sub_cancel, show n.succ+1-2 = n by omega]
    simp only [Nat.cast_succ, pow_succ]
    ring

theorem projection_power_evolves
    (hU : Evolves r U v (fun x => 1 - 2*U x))
    (hv : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ω ∂prob,
      let x := state r s ω
      inner3 (v x) (v x) = 2*U x*(1-U x)) (n : ℕ) :
    Evolves r (fun x => U x ^ (n+1))
      (fun x => (((n:ℝ)+1) * U x ^ n) • v x)
      (fun x => ((n:ℝ)+1)^2 * U x ^ n - ((n:ℝ)+1)*((n:ℝ)+2) * U x ^ (n+1)) := by
  refine (hU.pow (n+1)).replace ?_ ?_
  · intro s _
    exact ae_of_all _ fun ω => by simp
  · intro s hs
    filter_upwards [hv s hs] with ω hω
    dsimp only at hω ⊢
    rw [hω]
    exact projection_power_drift n _

theorem tangent_power_evolves
    (hU : Evolves r U v (fun x => 1 - 2*U x))
    (hT : Evolves r T w (fun x => -2*T x))
    (hv : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ω ∂prob,
      let x := state r s ω
      inner3 (v x) (v x) = 2*U x*(1-U x))
    (hw : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ω ∂prob,
      let x := state r s ω
      inner3 (w x) (v x) = (1-2*U x)*T x) (n : ℕ) :
    Evolves r (fun x => T x * U x ^ (n+1))
      (fun x => U x ^ (n+1) • w x + T x • ((((n:ℝ)+1) * U x ^ n) • v x))
      (fun x => ((n:ℝ)+1)*((n:ℝ)+2) * (T x * U x ^ n) -
        ((n:ℝ)+2)*((n:ℝ)+3) * (T x * U x ^ (n+1))) := by
  refine (hT.mul (projection_power_evolves hU hv n)).replace
    (fun _ _ => ae_of_all _ fun _ => rfl) ?_
  intro s hs
  filter_upwards [hw s hs] with ω hω
  dsimp only at hω ⊢
  rw [inner3_smul_right, hω, pow_succ]
  ring

variable [Fintype ι] [Nonempty ι]

/-- A linear combination of two evolving observables gives a continuous
drift of the mean, with the derivative taken within the nonnegative axis. -/
theorem Evolves.derivative_linear {F G b : Field ι} {a c : ℝ}
    (hf : Evolves r F v (fun x => a * G x - c * F x)) (hg : Evolves r G w b)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (average r F) (a * average r G t - c * average r F t) (Set.Ici 0) t := by
  refine hf.derivative (g := fun s => a * average r G s - c * average r F s)
    ((continuousOn_const.mul hg.continuous).sub (continuousOn_const.mul hf.continuous)) ?_ ht
  intro s hs
  unfold average
  rw [integral_sub ((hg.integrable hs).const_mul a) ((hf.integrable hs).const_mul c),
    integral_const_mul, integral_const_mul]

theorem projection_moment_derivative
    (hU : Evolves r U v (fun x => 1 - 2*U x))
    (hv : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ω ∂prob,
      let x := state r s ω
      inner3 (v x) (v x) = 2*U x*(1-U x))
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (projectionMoment r U (n+1))
      (((n:ℝ)+1)^2 * projectionMoment r U n t -
        ((n:ℝ)+1)*((n:ℝ)+2) * projectionMoment r U (n+1) t) (Set.Ici 0) t :=
  (projection_power_evolves hU hv n).derivative_linear (hU.pow n) ht

theorem tangent_moment_derivative_zero
    (U : Field ι) (hT : Evolves r T w (fun x => -2*T x))
    (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (tangentMoment r U T 0) (-2 * tangentMoment r U T 0 t) (Set.Ici 0) t := by
  have he : tangentMoment r U T 0 = average r T := by simp [tangentMoment]
  rw [he]
  refine hT.derivative (g := fun s => -2 * average r T s)
    (continuousOn_const.mul hT.continuous) ?_ ht
  intro s _
  exact integral_const_mul _ _

theorem tangent_moment_derivative
    (hU : Evolves r U v (fun x => 1 - 2*U x))
    (hT : Evolves r T w (fun x => -2*T x))
    (hv : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ω ∂prob,
      let x := state r s ω
      inner3 (v x) (v x) = 2*U x*(1-U x))
    (hw : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ω ∂prob,
      let x := state r s ω
      inner3 (w x) (v x) = (1-2*U x)*T x)
    (n : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (tangentMoment r U T (n+1))
      (((n:ℝ)+1)*((n:ℝ)+2) * tangentMoment r U T n t -
        ((n:ℝ)+2)*((n:ℝ)+3) * tangentMoment r U T (n+1) t) (Set.Ici 0) t :=
  (tangent_power_evolves hU hT hv hw n).derivative_linear (hT.mul (hU.pow n)) ht

/-- Projection moments require only the projection field and its own covariance. -/
theorem projection_moments
    (hU : Evolves r U v (fun x => 1 - 2*U x))
    (h : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ω ∂prob,
      let x := state r s ω
      0 ≤ U x ∧ U x ≤ 1 ∧ inner3 (v x) (v x) = 2*U x*(1-U x))
    (t : ℝ) (ht : 1 ≤ t) :
    ProjectionMoments prob t (fun ω => U (state r t ω)) := by
  have hz (s : ℝ) (_ : 0 ≤ s) : projectionMoment r U 0 s = 1 := by
    simp [projectionMoment, average]
  have hi (n : ℕ) : 0 ≤ projectionMoment r U n 0 ∧ projectionMoment r U n 0 ≤ 1 := by
    obtain ⟨ω, hω⟩ := (h 0 le_rfl).exists
    rw [state_zero] at hω
    rw [projectionMoment, average_zero]
    exact ⟨pow_nonneg hω.1 n, pow_le_one₀ hω.1 hω.2.1⟩
  intro n
  exact projection_decay (projectionMoment r U) hz hi
    (projection_moment_derivative hU (fun s hs => (h s hs).mono fun _ hx => hx.2.2)) n t ht

/-- The mixed inner product provides the cross term in the tangent recursion. -/
theorem tangent_moments
    (hU : Evolves r U v (fun x => 1 - 2*U x))
    (hT : Evolves r T w (fun x => -2*T x))
    (h : ∀ s : ℝ, 0 ≤ s → ∀ᵐ ω ∂prob,
      let x := state r s ω
      0 ≤ U x ∧ U x ≤ 1 ∧ inner3 (v x) (v x) = 2*U x*(1-U x) ∧
      inner3 (w x) (v x) = (1-2*U x)*T x ∧ |T x| ≤ 1)
    (t : ℝ) (ht : 1 ≤ t) :
    TangentMoments prob t (fun ω => U (state r t ω)) (fun ω => T (state r t ω)) := by
  have hi (n : ℕ) : |tangentMoment r U T n 0| ≤ 1 := by
    obtain ⟨ω, hω⟩ := (h 0 le_rfl).exists
    rw [state_zero] at hω
    rw [tangentMoment, average_zero, abs_mul, abs_of_nonneg (pow_nonneg hω.1 _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hω.1 hω.2.1)).trans hω.2.2.2.2
  intro n
  exact tangent_decay (tangentMoment r U T) hi (tangent_moment_derivative_zero U hT)
    (tangent_moment_derivative hU hT
      (fun s hs => (h s hs).mono fun _ hx => hx.2.2.1)
      (fun s hs => (h s hs).mono fun _ hx => hx.2.2.2.1)) n t ht

end Hubbard.Sphere
