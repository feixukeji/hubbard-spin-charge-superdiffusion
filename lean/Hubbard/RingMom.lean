module

public import Hubbard.TraceResponse

/-!
# Thermal moments of the ring polynomials

The probability space, the Brownian motion, its Taylor coefficients and
the physical matrix polynomials are fixed before the estimates. The same
moment cost works for every larger exponent, weight, polynomial, choice
of monomial orders and even length.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Hubbard.RingSeries
open Line RingTest TraceBrownian

variable (p : Model) {ι : Type*}

def variance (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ) :=
  ∫ ω, TraceSystem.m ω ^ 2 * TraceSystem.poly s z q 0 ω ^ 2 ∂prob

def overlap (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ) :=
  TraceSystem.response p * ∫ ω, TraceSystem.m ω * TraceSystem.driftValue s z q ω ∂prob

theorem length_of_cost {C : ℝ} {n N : ℕ} (hC : 16 ≤ C)
    (h : momentCost C N ≤ ((2*n:ℕ):ℝ)) : 8 ≤ n := by
  have hx : 1 ≤ ((N:ℝ)+1)^C := Real.one_le_rpow (by simp) (by linarith)
  have he : (16:ℝ) ≤ momentCost C N := by
    rw [momentCost]
    exact hC.trans ((le_mul_of_one_le_right (by linarith) hx).trans
      (by linarith [Real.add_one_le_exp (C*((N:ℝ)+1)^C)]))
  have : 16 ≤ 2*n := by exact_mod_cast he.trans h
  omega

theorem moments (hβ : 0 < p.β) (hu : p.U ≠ 0) (hh : p.h = 0) :
    ∃ C₀ ≥ (16:ℝ), ∀ C ≥ C₀, ∀ (N : ℕ) (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ),
      admissible N s z q → ∀ (n : ℕ) [NeZero n], 8 ≤ n →
        ‖ringExpect p (test p s z q n ^ 2) - (variance s z q : ℂ)‖ ≤
            momentCost C N * ((2*n:ℕ):ℝ)^(-1/2:ℝ) ∧
        ‖ringExpect p (RingWindow.total .spin n * test p s z q n) - (overlap p s z q : ℂ)‖ ≤
            momentCost C N * ((2*n:ℕ):ℝ)^(-1/2:ℝ) ∧
        ringNorm p (derivative p (test p s z q n)) ≤
            momentCost C N * ((2*n:ℕ):ℝ)^(-3/2:ℝ) := by
  obtain ⟨A,_,h⟩ := tensor_moments (ι := ι) p hh hβ hu
  refine ⟨max 16 A,le_max_left ..,?_⟩
  intro C hC N s z q ha n inst hn
  have he := h C ((le_max_right ..).trans hC) N s z q ha n hn
  rw [TraceSystem.pointValue p ha,TraceSystem.squareValue] at he
  exact he

end Hubbard.RingSeries

namespace Hubbard.Paper
open Line RingTest RingSeries TraceBrownian

/-- The thermal moment proposition, with bounds also for the imaginary
parts of the finite-volume errors. -/
theorem mom {ι : Type*} (p : Model) (hβ : 0 < p.β) (hu : p.U ≠ 0) (hh : p.h = 0) :
    ∃ C > (0:ℝ), ∀ (N : ℕ) (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ),
      admissible N s z q → ∀ (n : ℕ) (hL : momentCost C N ≤ ((2*n:ℕ):ℝ)),
        letI : NeZero n := ⟨by
          have := Real.exp_pos (C*((N:ℝ)+1)^C)
          rw [momentCost] at hL
          rintro rfl
          simp at hL
          linarith⟩
        let A := test p s z q n
        let K := momentCost C N
        let L := ((2*n:ℕ):ℝ)
        star A = A ∧ Commute (Gaussian.normalizedSpin p (2*n)) (hermPoly p s z q n) ∧
        Integrable (fun ω => TraceSystem.m ω ^ 2 * TraceSystem.poly s z q 0 ω ^ 2) prob ∧
        Integrable (fun ω => TraceSystem.m ω * TraceSystem.driftValue s z q ω) prob ∧
        ‖ringExpect p (A^2) - (variance s z q : ℂ)‖ ≤ K * L^(-1/2:ℝ) ∧
        ‖ringExpect p (RingWindow.total .spin n * A) - (overlap p s z q : ℂ)‖ ≤ K * L^(-1/2:ℝ) ∧
        ringNorm p (derivative p A) ≤ K * L^(-3/2:ℝ) := by
  obtain ⟨C,hC,h⟩ := moments (ι := ι) p hβ hu hh
  refine ⟨C,by linarith,?_⟩
  intro N s z q ha n hL
  have hn := length_of_cost hC hL
  let _ : NeZero n := ⟨by omega⟩
  exact ⟨test_self p s z q,herm_comm p s z q,TraceSystem.square_integrable s z q,
    (TraceSystem.mixed_deriv_integral ha).1,h C le_rfl N s z q ha n hn⟩

end Hubbard.Paper
