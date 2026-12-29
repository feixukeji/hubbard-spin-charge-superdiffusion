module

public import Hubbard.RingTestPhysical
public import Hubbard.RingTestScales
public import Hubbard.RingTestAbsorb

/-!
# From the polynomial moment estimates to an all-time lower bound

The static matrix estimates are proved in `RingTests.lean`. The choice
of the physical ring and the number of dyadic scales is made below.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingTest
open RingWindow Thermal

variable (p : Model) (q : Channel) {j : ℕ} {C a M : ℝ}

/-- For a sum of k polynomial tests starting at dyadic scale j, d is
its complexity, b its limiting current overlap and V its limiting
second moment. The same limiting scalars apply to every large ring.
The three inequalities concern the actual normalized Gibbs trace
and commutator at time zero. -/
def MomentTests (j : ℕ) (C a M : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ (d : ℕ) (V b : ℝ),
    (d:ℝ) ≤ Real.exp (C * maxRadius j k^2) ∧ V ≤ M*k ∧ a*k ≤ |b| ∧
    ∀ n : ℕ, momentCost C d ≤ ((2*n:ℕ):ℝ) → ∃ A : Chain.Space (2*n),
      star A = A ∧
      |(ringExpect p (A^2)).re - V| ≤ momentCost C d * ((2*n:ℕ):ℝ)^(-1/2:ℝ) ∧
      ‖ringExpect p (total q n * A) - (b:ℂ)‖ ≤ momentCost C d * ((2*n:ℕ):ℝ)^(-1/2:ℝ) ∧
      ringNorm p (derivative p A) ≤ momentCost C d * ((2*n:ℕ):ℝ)^(-3/2:ℝ)

/-- The lower bound in units of the number of dyadic scales. -/
theorem scale_lower (hf : match q with | .spin => p.h = 0 | .charge => p.μ = 0)
    (hU : p.U ≠ 0) (hC : 0 < C) (ha : 0 < a) (hM : 0 ≤ M)
    (tests : MomentTests p q j C a M) :
    ∀ᶠ T : ℝ in atTop, energyFactor a lengthFactor M * T * (scaleCount T:ℝ) ≤
      tD (lineDiffusion p q) T := by
  obtain ⟨γ,hγ,hγ',B,hB,h⟩ := physical p q hf hU
  have hr := energyFactor_pos ha lengthFactor_pos hM
  filter_upwards [scaleCount_bounds j,cost_on_scales j hC (show 0 < γ/4 by positivity),
    small_errors ha hB hγ hγ',eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (2 * cost p / energyFactor a lengthFactor M)] with T hk hd he ht hc
  have ht₀ := zero_lt_one.trans_le ht
  obtain ⟨hw,hw'⟩ := length_bounds ht
  have hL : T ≤ ((2*halfLength T:ℕ):ℝ) :=
    le_trans (by linarith : T ≤ 1+T) (length_le ht₀.le hw)
  obtain ⟨d,V,b,hd',hv,hb,hA⟩ := tests (scaleCount T) (by exact_mod_cast hk.1)
  have hK : 0 ≤ momentCost C d := (Real.exp_pos _).le
  obtain ⟨hK',hy,hx⟩ := he _ _ hK (hd d hd') hL
  obtain ⟨A,hs,mnorm,mcurrent,merror⟩ := hA (halfLength T) hK'
  have htest := (h (halfLength T) T ht₀.le hw).2 A _ V b hs hK mnorm mcurrent merror
  have hε : 2 * cost p * Real.exp (-(decay p/2) * ((2*halfLength T:ℕ):ℝ)) ≤
      energyFactor a lengthFactor M * T := by
    refine (mul_le_of_le_one_right (mul_nonneg (by norm_num) (cost_pos p).le)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by linarith [decay_pos p]) (ht₀.le.trans hL)))).trans ?_
    rw [mul_comm (energyFactor a lengthFactor M)]
    exact (div_le_iff₀ hr).mp hc
  rw [← integrated_norm_sq]
  exact absorb_test ha lengthFactor_pos hM ht₀ hk.1 (ht₀.le.trans hL) hw'
    (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (cost_pos p).le)
      (Real.exp_pos _).le) hε hv hb hx hy htest

/-- Conditional only on the uniform moment tests above, the exponent and
intermediate ring bounds are derived separately from the physical model. -/
theorem all_time (hf : match q with | .spin => p.h = 0 | .charge => p.μ = 0)
    (hU : p.U ≠ 0) (hC : 0 < C) (ha : 0 < a) (hM : 0 ≤ M)
    (tests : MomentTests p q j C a M) :
    ∃ c > (0:ℝ), ∀ᶠ T : ℝ in atTop,
      c * T * Real.log (Real.log (Real.log T)) ≤ tD (lineDiffusion p q) T := by
  have hr := energyFactor_pos ha lengthFactor_pos hM
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨energyFactor a lengthFactor M / (16 * Real.log 2),by positivity,?_⟩
  filter_upwards [scale_lower p q hf hU hC ha hM tests, scaleCount_bounds j,
    eventually_ge_atTop (0:ℝ)] with T he hk ht
  refine le_trans ?_ he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hk.2.1 (mul_nonneg hr.le ht))
  exact le_of_eq (by ring)

end Hubbard.Line.RingTest
