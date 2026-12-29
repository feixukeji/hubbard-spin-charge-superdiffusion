module

public import Hubbard.RingTestMatrix
public import Hubbard.RingTestPower

/-!
# The periodic test inequality of Section 7

The test is an actual self-adjoint matrix on the length-2n Fock space.
The three numerical moment estimates are kept separate. In the notation of
the paper, A is m_L P_L, V is the limiting second moment and b is the
limiting current overlap, including the factor 1/(2χ). No bound on the
evolved pairing or on the integrated current of the ring is assumed.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingTest
open RingWindow Thermal

variable (p : Model) (q : Channel) {n : ℕ} {C K V b γ T : ℝ}

/-- Integration of a uniform error in the complex pairing. -/
theorem pairing_integral (A : Chain.Space (2*n)) (hT : 0 ≤ T)
    {D : ℝ} (h : ∀ s : ℝ, 0 ≤ s → s ≤ T →
      ‖pairing p A (evolve s (ringH p (2*n)) (total q n)) - (b:ℂ)‖ ≤ D) :
    ‖pairing p A (integratedTotal p q n T) - T • (b:ℂ)‖ ≤ D * T := by
  let f := fun s => evolve s (ringH p (2*n)) (total q n)
  have hc : Continuous f := continuous_evolve p (total q n)
  have he : Continuous (fun s => pairing p A (f s)) := (pairing p A).continuous.comp hc
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T) (f := fun s => pairing p A (f s) - (b:ℂ)) (C := D)
    (fun s hs => by
      rw [Set.uIoc_of_le hT] at hs
      exact h s hs.1.le hs.2)
  rw [intervalIntegral.integral_sub
      (f := fun s => pairing p A (f s)) (g := fun _ => (b:ℂ))
      (he.intervalIntegrable 0 T) (continuous_const.intervalIntegrable 0 T),
    intervalIntegral.integral_const,sub_zero,abs_of_nonneg hT,
    (pairing p A).intervalIntegral_comp_comm (hc.intervalIntegrable 0 T)] at h₁
  exact h₁

/-- The transfer to the derivative of the test and the Section 5 saving
give the same power at every time in [0,T]. -/
theorem overlap_bound (hγ : γ ≤ 1)
    (hs : ∀ t : ℝ, 1 ≤ t → tD (lineDiffusion p q) t ≤ C * t^(2-γ))
    (hK : 0 ≤ K) (hw : speed * (1+T) ≤ ((2*n:ℕ):ℝ))
    (A : Chain.Space (2*n))
    (mcurrent : ‖ringExpect p (total q n * A) - (b:ℂ)‖ ≤ K * ((2*n:ℕ):ℝ)^(-1/2:ℝ))
    (merror : ringNorm p (derivative p A) ≤ K * ((2*n:ℕ):ℝ)^(-3/2:ℝ))
    (s : ℝ) (hu : 0 ≤ s) (hut : s ≤ T) :
    ‖pairing p A (evolve s (ringH p (2*n)) (total q n)) - (b:ℂ)‖ ≤
      (1 + coefficient p q C) * K * ((2*n:ℕ):ℝ)^(-γ/2) := by
  have hL : 1 ≤ ((2*n:ℕ):ℝ) := by linarith [length_le (hu.trans hut) hw]
  have hp := zero_lt_one.trans_le hL
  have he := (drift_bound p q A s).trans (mul_le_mul
    (integrated_bound p q hγ hs n hw hu hut) merror
    (Real.sqrt_nonneg _) (mul_nonneg (coefficient_nonneg p q C) (Real.rpow_nonneg hp.le _)))
  have h₁ := mcurrent.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hL (by linarith : (-1/2:ℝ) ≤ -γ/2)) hK)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ringExpect p (total q n * A)) _).trans
    ((add_le_add he h₁).trans_eq ?_)
  rw [mul_mul_mul_comm (coefficient p q C) _ K _,← Real.rpow_add hp,
    show (3/2-γ/2)+(-3/2) = -γ/2 by ring]
  ring

/-- The ring test with the energy and both polynomial error terms explicit. -/
theorem ringtest (hγ : γ ≤ 1)
    (hs : ∀ t : ℝ, 1 ≤ t → tD (lineDiffusion p q) t ≤ C * t^(2-γ))
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hw : speed * (1+T) ≤ ((2*n:ℕ):ℝ))
    (A : Chain.Space (2*n)) (hA : star A = A)
    (mnorm : |(ringExpect p (A^2)).re - V| ≤ K * ((2*n:ℕ):ℝ)^(-1/2:ℝ))
    (mcurrent : ‖ringExpect p (total q n * A) - (b:ℂ)‖ ≤ K * ((2*n:ℕ):ℝ)^(-1/2:ℝ))
    (merror : ringNorm p (derivative p A) ≤ K * ((2*n:ℕ):ℝ)^(-3/2:ℝ)) :
    T * (|b| - (1 + coefficient p q C) * K * ((2*n:ℕ):ℝ)^(-γ/2)) ≤
      Real.sqrt (((2*n:ℕ):ℝ) * (‖integrated (lineCurrent p q) T‖^2 +
        2 * cost p * Real.exp (-(decay p/2) * ((2*n:ℕ):ℝ)))) *
      Real.sqrt (V + K * ((2*n:ℕ):ℝ)^(-1/2:ℝ)) := by
  have ha : ringNorm p A ≤ Real.sqrt (V + K * ((2*n:ℕ):ℝ)^(-1/2:ℝ)) := by
    rw [ringNorm,hA,← sq]
    apply Real.sqrt_le_sqrt
    linarith [(le_abs_self _).trans mnorm]
  have he := Real.sqrt_le_sqrt (energy_bound p q n hw hT le_rfl)
  rw [Real.sqrt_sq (show 0 ≤ ringNorm p (integratedTotal p q n T) from Real.sqrt_nonneg _)] at he
  have h₁ := (cauchy p (integratedTotal p q n T) A).trans
    (mul_le_mul he ha (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h₂ := pairing_integral p q A hT (overlap_bound p q hγ hs hK hw A mcurrent merror)
  have h₃ := norm_le_norm_sub_add (T • (b:ℂ)) (pairing p A (integratedTotal p q n T))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hT,
    norm_sub_rev] at h₃
  linarith only [h₁,h₂,h₃]

/-- Specialization to the quantitative Section 5 estimate. -/
theorem ringtest_section5 (h : Section5Input (lineCurrent p q))
    (hK : 0 ≤ K) (hT : 0 ≤ T) (hw : speed * (1+T) ≤ ((2*n:ℕ):ℝ))
    (A : Chain.Space (2*n)) (hA : star A = A)
    (mnorm : |(ringExpect p (A^2)).re - V| ≤ K * ((2*n:ℕ):ℝ)^(-1/2:ℝ))
    (mcurrent : ‖ringExpect p (total q n * A) - (b:ℂ)‖ ≤ K * ((2*n:ℕ):ℝ)^(-1/2:ℝ))
    (merror : ringNorm p (derivative p A) ≤ K * ((2*n:ℕ):ℝ)^(-3/2:ℝ)) :
    T * (|b| - (1 + coefficient p q (16*h.expansion.C^2)) * K *
        ((2*n:ℕ):ℝ)^(-(min (Section5Input.gamma h.expansion.κ) 1)/2)) ≤
      Real.sqrt (((2*n:ℕ):ℝ) * (‖integrated (lineCurrent p q) T‖^2 +
        2 * cost p * Real.exp (-(decay p/2) * ((2*n:ℕ):ℝ)))) *
      Real.sqrt (V + K * ((2*n:ℕ):ℝ)^(-1/2:ℝ)) :=
  ringtest p q (min_le_right _ _) (section5_bound p q h) hK hT hw A hA mnorm mcurrent merror

end Hubbard.Line.RingTest
