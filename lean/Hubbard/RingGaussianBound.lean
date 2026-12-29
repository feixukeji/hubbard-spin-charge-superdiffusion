module

public import Hubbard.RingGaussianLaw
public import Hubbard.RingGaussianPair

/-! # Quantitative stability of the Gaussian pairing recursion -/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Gaussian

theorem pairing_step {X Y W z : ℂ} {a b k : ℕ} {L C D E χ H : ℝ}
    (hL : 0 ≤ L) (hχ : 0 ≤ χ) (hc : 0 ≤ C) (hz : ‖z‖ = L * χ)
    (hx : ‖X - (a:ℂ)*Y*W‖ ≤ H * L^k)
    (hy : ‖Y-z‖ ≤ C) (hw : ‖W‖ ≤ D * L^k)
    (he : L * ‖W - (b:ℂ)*z^k‖ ≤ E * L^k) :
    L * ‖X - ((a*b:ℕ):ℂ) * z^(k+1)‖ ≤
      (H + (a:ℝ) * (C*D + χ*E)) * L^(k+1) := by
  have h₁ : ‖(Y-z)*W‖ ≤ C * (D * L^k) := by
    rw [norm_mul]
    exact mul_le_mul hy hw (norm_nonneg _) hc
  have h₂ : ‖z*(W-(b:ℂ)*z^k)‖ ≤ χ * (E * L^k) := by
    rw [norm_mul,hz,mul_comm L,mul_assoc]
    exact mul_le_mul_of_nonneg_left he hχ
  have h₃ : ‖(a:ℂ) * ((Y-z)*W + z*(W-(b:ℂ)*z^k))‖ ≤
      (a:ℝ) * (C*(D*L^k) + χ*(E*L^k)) := by
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add h₁ h₂))
      (Nat.cast_nonneg _)
  rw [show X - ((a*b:ℕ):ℂ) * z^(k+1) =
      (X-(a:ℂ)*Y*W) + (a:ℂ) * ((Y-z)*W + z*(W-(b:ℂ)*z^k)) by
    rw [Nat.cast_mul,pow_succ]; ring]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add hx h₃)) hL).trans_eq ?_
  rw [pow_succ]
  ring

theorem normalized_bound {X : ℂ} {L χ E : ℝ} {k a : ℕ}
    (hL : 0 < L) (hχ : 0 < χ)
    (h : L * ‖X - (a:ℂ) * ((L:ℂ)*(χ:ℂ))^k‖ ≤ E * L^k) :
    ‖((Real.sqrt (χ*L):ℂ)⁻¹)^(2*k) * X - (a:ℂ)‖ ≤ E / χ^k / L := by
  have hp := mul_pos hχ hL
  have hz : ((L:ℂ)*(χ:ℂ))^k ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne')
      (Complex.ofReal_ne_zero.mpr hχ.ne'))
  have he : (Real.sqrt (χ*L):ℂ)^2 = (L:ℂ)*(χ:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hp.le,Complex.ofReal_mul,mul_comm]
  rw [inv_pow,pow_mul,he,inv_mul_eq_div,div_sub' hz,mul_comm (((L:ℂ)*(χ:ℂ))^k) (a:ℂ),norm_div,norm_pow,norm_mul,
    Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hL.le,Real.norm_of_nonneg hχ.le]
  rw [div_le_div_iff₀ (by positivity) hL,div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_pow]
  calc
    _ = L * ‖X - (a:ℂ)*((L:ℂ)*(χ:ℂ))^k‖ * χ^k := by ring
    _ ≤ (E * L^k) * χ^k := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by ring

end Hubbard.Line.Gaussian
