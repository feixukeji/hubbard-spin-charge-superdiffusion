module

public import Hubbard.RingTest
public import Hubbard.CubicControl
public import Hubbard.ScaleRecursion
public import Hubbard.LineShibaBox

/-!
# Physical ring estimates in the two channels

The exponent and prefactor are supplied by the cubic construction, with
Shiba duality on the line in the charge case. Both current integrals
and every test matrix below live on the specified periodic Hamiltonian.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingTest
open RingWindow Thermal

variable (p : Model) (q : Channel)

theorem spin_power (hh : p.h = 0) (hU : p.U ≠ 0) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      tD (lineDiffusion p .spin) t ≤ C * t^(2-γ) := by
  obtain ⟨κ,hκ,hκ',C,hC,h⟩ := cubic_control p hh hU
  let H := Section5Input.of_cubic_steps (yangianFlow p) hκ hκ' hC h
  exact ⟨_,lt_min (Section5Input.gamma_pos H.expansion.κ_pos) zero_lt_one,
    min_le_right _ _,_,section5_bound p .spin H⟩

theorem physical_power (hf : match q with | .spin => p.h = 0 | .charge => p.μ = 0)
    (hU : p.U ≠ 0) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      tD (lineDiffusion p q) t ≤ C * t^(2-γ) := by
  cases q with
  | spin => exact spin_power p hf hU
  | charge =>
    have he : lineDiffusion p.shiba .spin = lineDiffusion p .charge := by
      simpa only [Model.shiba_shiba] using
        (show lineDiffusion p.shiba .spin = lineDiffusion p.shiba.shiba .charge from
          lineDiffusion_shiba _)
    rw [← he]
    exact spin_power p.shiba hf (neg_ne_zero.mpr hU)

/-- The first conclusion is unconditional on the matrix test. In the second
one the three numerical inequalities are exactly the additional estimates
needed from the polynomial construction. The constants are independent
of time, length, test and moment data. -/
theorem physical (hf : match q with | .spin => p.h = 0 | .charge => p.μ = 0)
    (hU : p.U ≠ 0) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (T : ℝ), 0 ≤ T →
      speed * (1+T) ≤ ((2*n:ℕ):ℝ) →
      (∀ s : ℝ, 0 ≤ s → s ≤ T →
        ringNorm p (integratedTotal p q n s) ≤ B * ((2*n:ℕ):ℝ) ^ (3/2-γ/2)) ∧
      (∀ (A : Chain.Space (2*n)) (K V b : ℝ), star A = A → 0 ≤ K →
        |(ringExpect p (A^2)).re - V| ≤ K * ((2*n:ℕ):ℝ)^(-1/2:ℝ) →
        ‖ringExpect p (total q n * A) - (b:ℂ)‖ ≤ K * ((2*n:ℕ):ℝ)^(-1/2:ℝ) →
        ringNorm p (derivative p A) ≤ K * ((2*n:ℕ):ℝ)^(-3/2:ℝ) →
        T * (|b| - (1 + B) * K * ((2*n:ℕ):ℝ)^(-γ/2)) ≤
          Real.sqrt (((2*n:ℕ):ℝ) * (‖integrated (lineCurrent p q) T‖^2 +
            2 * cost p * Real.exp (-(decay p/2) * ((2*n:ℕ):ℝ)))) *
          Real.sqrt (V + K * ((2*n:ℕ):ℝ)^(-1/2:ℝ))) := by
  obtain ⟨γ,hγ,hγ',C,hs⟩ := physical_power p q hf hU
  refine ⟨γ,hγ,hγ',_,coefficient_nonneg p q C,fun n T hT hw => ⟨?_,?_⟩⟩
  · exact fun _ hu hut => integrated_bound p q hγ' hs n hw hu hut
  · intro A K V b hA hK mnorm mcurrent merror
    exact ringtest p q hγ' hs hK hT hw A hA mnorm mcurrent merror


end Hubbard.Line.RingTest
