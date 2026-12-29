module

public import Hubbard.RingTestPower

/-!
# Quantitative absorption of the errors in the ring test

The norm bound uses the square root of the upper second moment. The
current bound is squared only after checking its lower side is positive.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingTest
open RingWindow Thermal

variable {a B D E L M T V K b k γ ε : ℝ}

theorem small_errors (ha : 0 < a) (hb : 0 ≤ B) (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    ∀ᶠ T : ℝ in atTop, ∀ K L : ℝ, 0 ≤ K → K ≤ T^(γ/4) → T ≤ L →
      K ≤ L ∧ K * L^(-1/2:ℝ) ≤ 1 ∧ (1+B) * K * L^(-γ/2) ≤ a/2 := by
  have h := tendsto_rpow_neg_atTop (show 0 < γ/4 by positivity)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    h.eventually (gt_mem_nhds (show 0 < a/2/(1+B) by positivity))] with T ht he
  intro K L hK hK' hL
  have ht₀ := zero_lt_one.trans_le ht
  have hL₁ := ht.trans hL
  have hd : K * L^(-γ/2) ≤ T^(-(γ/4)) := by
    refine (mul_le_mul hK' (Real.rpow_le_rpow_of_nonpos ht₀ hL (by linarith))
      (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg ht₀.le _)).trans_eq ?_
    rw [← Real.rpow_add ht₀,show γ/4 + -γ/2 = -(γ/4) by ring]
  refine ⟨?_,?_,?_⟩
  · exact hK'.trans ((Real.rpow_le_rpow_of_exponent_le ht
      (show γ/4 ≤ 1 by linarith)).trans ((Real.rpow_one _).le.trans hL))
  · refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL₁
      (show (-1/2:ℝ) ≤ -γ/2 by linarith)) hK).trans (hd.trans ?_)
    exact (Real.rpow_le_rpow_of_exponent_le ht (show -(γ/4) ≤ 0 by linarith)).trans
      (Real.rpow_zero _).le
  · rw [mul_assoc,mul_comm (1+B),← le_div_iff₀ (by positivity)]
    exact hd.trans (le_of_lt he)

def energyFactor (a M D : ℝ) := a^2 / (8 * M * (D+1))

theorem energyFactor_pos (ha : 0 < a) (hM : 0 < M) (hD : 0 ≤ D) :
    0 < energyFactor a M D := by
  unfold energyFactor
  positivity

theorem absorb_test (ha : 0 < a) (hM : 0 < M) (hD : 0 ≤ D)
    (ht : 0 < T) (hk : 1 ≤ k) (hL : 0 ≤ L) (hL' : L ≤ M*T)
    (hE : 0 ≤ E) (he : 0 ≤ ε) (he' : ε ≤ energyFactor a M D*T)
    (hv : V ≤ D*k) (hb : a*k ≤ |b|)
    {x y : ℝ} (hx : x ≤ a/2) (hy : y ≤ 1)
    (htest : T * (|b|-x) ≤ Real.sqrt (L * (E+ε)) * Real.sqrt (V+y)) :
    energyFactor a M D * T * k ≤ E := by
  have hk₀ := zero_lt_one.trans_le hk
  have h₁ : a/2*k ≤ |b|-x := by linarith [mul_le_mul_of_nonneg_left hk ha.le]
  have h₂ : V+y ≤ (D+1)*k := by linarith
  have h₃ := (mul_le_mul_of_nonneg_left h₁ ht.le).trans (htest.trans
    (mul_le_mul (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hL' (add_nonneg hE he)))
      (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  rw [mul_pow (Real.sqrt _) (Real.sqrt _),Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)] at h₄
  have h₅ : 2 * (energyFactor a M D * T * k) ≤ E+ε := by
    unfold energyFactor
    field_simp
    apply le_of_mul_le_mul_right _ (show 0 < T*k by positivity)
    linarith only [h₄]
  linarith only [h₅,he',le_mul_of_one_le_right
    (mul_nonneg (energyFactor_pos ha hM hD).le ht.le) hk]

end Hubbard.Line.RingTest
