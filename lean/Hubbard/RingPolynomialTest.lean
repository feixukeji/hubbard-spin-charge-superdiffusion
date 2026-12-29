module

public import Hubbard.RingMomentError
public import Hubbard.RingTestPhysical

/-! # The physical ring inequality before taking the static limit -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open Line RingMarked RingTest RingWindow Real

variable (p : Model) {ι : Type*}

private theorem complex_integral {n : ℕ} (T : ℝ) (hT : 0 ≤ T) (A : Chain.Space (2*n))
    {D : ℝ} (hd : ∀ s : ℝ, 0 ≤ s → s ≤ T →
      ‖pairing p A (Thermal.evolve s (ringH p (2*n)) (total .spin n)) -
        ringExpect p (total .spin n * A)‖ ≤ D) :
    T * (‖ringExpect p (total .spin n * A)‖ - D) ≤
      ringNorm p (integratedTotal p .spin n T) * ringNorm p A := by
  let f := fun s => Thermal.evolve s (ringH p (2*n)) (total .spin n)
  let b := ringExpect p (total .spin n * A)
  have hc : Continuous f := continuous_evolve p (total .spin n)
  have he : Continuous (fun s => pairing p A (f s)) := (pairing p A).continuous.comp hc
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T) (f := fun s => pairing p A (f s) - b) (C := D)
    (fun s hs => by
      rw [Set.uIoc_of_le hT] at hs
      exact hd s hs.1.le hs.2)
  rw [intervalIntegral.integral_sub
      (f := fun s => pairing p A (f s)) (g := fun _ => b)
      (he.intervalIntegrable 0 T) (continuous_const.intervalIntegrable 0 T),
    intervalIntegral.integral_const,sub_zero,abs_of_nonneg hT,
    (pairing p A).intervalIntegral_comp_comm (hc.intervalIntegrable 0 T)] at h₁
  have h₂ := norm_le_norm_sub_add (T • b) (pairing p A (integratedTotal p .spin n T))
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hT,norm_sub_rev] at h₂
  change ‖pairing p A (integratedTotal p .spin n T) - T • b‖ ≤ D*T at h₁
  change T * (‖b‖ - D) ≤ _
  linarith only [h₁,h₂,cauchy p (integratedTotal p .spin n T) A]

/-- The bound for the actual periodic Gibbs moments, with no limiting
norm or overlap supplied. The current expectation can be complex. -/
theorem polynomial_test (hh : p.h = 0) (hu : p.U ≠ 0) :
    ∃ γ > (0:ℝ), ∃ B ≥ (0:ℝ), ∃ C₀ > (0:ℝ), ∀ C ≥ C₀,
      ∀ N : ℕ, ∀ (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ),
      admissible N s z q → ∀ (n : ℕ) (hn : 6 ≤ n),
        letI : NeZero n := ⟨by omega⟩
        ∀ T : ℝ, 0 ≤ T → speed * (1+T) ≤ ((2*n:ℕ):ℝ) →
        let A := test p s z q n
        T * (‖ringExpect p (total .spin n * A)‖ -
          B * momentCost C N * ((2*n:ℕ):ℝ)^(-γ/2)) ≤
            √(((2*n:ℕ):ℝ) * (tD (lineDiffusion p .spin) T +
              2 * cost p * exp (-(decay p/2) * ((2*n:ℕ):ℝ)))) *
            √(ringExpect p (A^2)).re := by
  obtain ⟨γ,hγ,_,B,hB,h⟩ := physical p .spin hh hu
  obtain ⟨C₀,hC₀,herr⟩ := merror (ι := ι) p hh hu
  refine ⟨γ,hγ,B,hB,C₀,hC₀,?_⟩
  intro C hC N s z q had n hn
  let _ : NeZero n := ⟨by omega⟩
  intro T hT hw A
  have hx := herr C hC N s z q had n hn
  have hL : 0 < ((2*n:ℕ):ℝ) := by positivity
  have he := Real.sqrt_le_sqrt (energy_bound p .spin n hw hT le_rfl)
  rw [Real.sqrt_sq (show 0 ≤ ringNorm p (integratedTotal p .spin n T) from Real.sqrt_nonneg _),
    integrated_norm_sq] at he
  have ha : √(ringExpect p (A^2)).re = ringNorm p A := by
    rw [ringNorm,show star A = A from test_self p s z q,sq]
  rw [ha]
  refine (complex_integral p T hT A ?_).trans
    (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))
  intro t ht htt
  refine (drift_bound p .spin A t).trans ((mul_le_mul ((h n T hT hw).1 t ht htt)
    hx (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
  rw [mul_mul_mul_comm,← Real.rpow_add hL,show (3/2-γ/2)+(-3/2) = -γ/2 by ring]

end Hubbard.RingSeries
