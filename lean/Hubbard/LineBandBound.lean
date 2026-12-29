module

public import Hubbard.LineBandFactor
public import Hubbard.LineMomentumBound

/-!
# Estimates for the factorized Fourier term
-/

@[expose] public section
noncomputable section
open Real
namespace Hubbard.Line
open CARTrace

variable {p : Model} {A B : ChainAlg} {D : Finset ℤ} {v : ℤ → ℂ}
  {R C L W : ℝ}

def bandLocal (p : Model) := Real.sqrt (momentumBound p * 3 * 2^2)

theorem bandLocal_pos (p : Model) : 0 < bandLocal p := by
  have hp := momentumBound_pos p
  unfold bandLocal
  positivity

theorem bandLocal_le (p : Model) (ha : A ∈ evenAlg annihilate (around 0 1))
    (hna : ‖A‖ ≤ 2) (k : ℝ) : momentumNorm p k A ≤ bandLocal p := by
  apply Real.sqrt_le_sqrt
  refine (Complex.re_le_norm _).trans
    ((norm_tsum_phase_chainCov_le p k (evenAlg_le ha)).trans ?_)
  have hp := momentumBound_pos p
  rw [show ((0:ℤ)+↑(1:ℕ) - (0-↑(1:ℕ))).natAbs = 2 by decide, Nat.cast_ofNat,
    show (2:ℝ) + 1 = 3 by norm_num]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hna 2) (by positivity)

theorem bandLocal_flow_le (p : Model) (ha : A ∈ evenAlg annihilate (around 0 1))
    (hna : ‖A‖ ≤ 2) (t k : ℝ) : momentumNorm p k (flow p t A) ≤ bandLocal p := by
  simp only [momentumNorm, momentumPair, pairAt_flow]
  exact bandLocal_le p ha hna k

theorem continuous_band_main (D : Finset ℤ) (v : ℤ → ℂ)
    (ha : Summable (pairAt p A A)) (hb : Summable (pairAt p B B)) :
    Continuous (fun k => ‖bandPolynomial D v k‖^2 * momentumNorm p k A ^ 2 *
      momentumNorm p (-k) B ^ 2) :=
  (((continuous_bandPolynomial D v).norm.pow 2).mul ((continuous_momentumNorm ha).pow 2)).mul
    (((continuous_momentumNorm hb).comp continuous_neg).pow 2)

theorem band_main_static (D : Finset ℤ) (v : ℤ → ℂ)
    (ha : Summable (pairAt p A A)) (hb : Summable (pairAt p B B))
    (hx : ∀ k, momentumNorm p k A ≤ L) (hy : ∀ k, momentumNorm p k B ≤ L) :
    bandRealIntegral (fun k => ‖bandPolynomial D v k‖^2 * momentumNorm p k A ^ 2 *
      momentumNorm p (-k) B ^ 2) ≤ L^4 * ∑ i ∈ D, ‖v i‖^2 := by
  rw [← band_parseval D v, ← bandRealIntegral_const_mul]
  refine bandRealIntegral_mono (continuous_band_main D v ha hb)
    (((continuous_bandPolynomial D v).norm.pow 2).const_mul _) fun k _ => ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (momentumNorm_nonneg ..) (hx k) 2) (sq_nonneg _))
    (pow_le_pow_left₀ (momentumNorm_nonneg ..) (hy (-k)) 2) (sq_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem band_main_bound (hv : ∀ i ∉ D, v i = 0)
    (ha : Summable (pairAt p A A)) (hb : Summable (pairAt p B B))
    (hx : ∀ k, momentumNorm p k A ≤ C * (1 + R * |k|) * W)
    (hy : ∀ k, momentumNorm p k B ≤ L) :
    bandRealIntegral (fun k => ‖bandPolynomial D v k‖^2 * momentumNorm p k A ^ 2 *
      momentumNorm p (-k) B ^ 2) ≤ 2*(C*W*L)^2*((∑ i ∈ D, ‖v i‖^2) +
        R^2*((π/2)^2*∑ i ∈ diffBand D, ‖v (i+1) - v i‖^2)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (band_parseval_weighted hv R)
    (show 0 ≤ 2*(C*W*L)^2 by positivity))
  rw [← bandRealIntegral_const_mul]
  refine bandRealIntegral_mono (continuous_band_main D v ha hb)
    (((show Continuous (fun k : ℝ => 1 + R^2*k^2) by fun_prop).mul
      ((continuous_bandPolynomial D v).norm.pow 2)).const_mul _) fun k _ => ?_
  have hw : (1 + R * |k|)^2 ≤ 2 * (1 + R^2*k^2) := by
    have hh := sq_nonneg (1 - R * |k|)
    rw [sub_sq,mul_pow, sq_abs] at hh
    rw [add_sq,mul_pow,sq_abs]
    linarith
  calc
    _ ≤ ‖bandPolynomial D v k‖^2 * (C * (1 + R * |k|) * W)^2 * L^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (momentumNorm_nonneg ..) (hx k) 2) (sq_nonneg _))
        (pow_le_pow_left₀ (momentumNorm_nonneg ..) (hy (-k)) 2) (sq_nonneg _) (by positivity)
    _ = (C*W*L)^2 * ‖bandPolynomial D v k‖^2 * (1+R*|k|)^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hw
      (show 0 ≤ (C*W*L)^2 * ‖bandPolynomial D v k‖^2 by positivity)).trans_eq (by ring)

end Hubbard.Line