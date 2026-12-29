module

public import Hubbard.LineSeparated
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Displaced products, their Fourier polynomials and normalized integrals
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
namespace Hubbard.Line

def bandProduct (D : Finset ℤ) (v : ℤ → ℂ) (A B : ChainAlg) : ChainAlg :=
  ∑ r ∈ D, v r • (A * translate r B)

def bandPolynomial (D : Finset ℤ) (v : ℤ → ℂ) (k : ℝ) : ℂ :=
  ∑ r ∈ D, v r * phase k r

def momentumNorm (p : Model) (k : ℝ) (A : ChainAlg) : ℝ :=
  Real.sqrt (momentumPair p k A A).re

def bandIntegral (f : ℝ → ℂ) : ℂ := (∫ k in Set.Ioc (-π) π, f k) / (2 * π : ℂ)

def bandRealIntegral (f : ℝ → ℝ) : ℝ := (∫ k in Set.Ioc (-π) π, f k) / (2 * π)

theorem momentumNorm_nonneg (p : Model) (k : ℝ) (A : ChainAlg) :
    0 ≤ momentumNorm p k A := Real.sqrt_nonneg _

open scoped ComplexOrder in
theorem momentumPair_eq_sq {p : Model} {A : ChainAlg} (h : Summable (pairAt p A A)) (k : ℝ) :
    momentumPair p k A A = ((momentumNorm p k A ^ 2 : ℝ) : ℂ) := by
  have hh : 0 ≤ momentumPair p k A A := chainCov_phase_sum_nonneg p k h
  obtain ⟨hr, hi⟩ := Complex.nonneg_iff.mp hh
  rw [momentumNorm, Real.sq_sqrt hr]
  exact Complex.ext rfl hi.symm

theorem bandIntegral_real (f : ℝ → ℝ) :
    bandIntegral (fun k => (f k : ℂ)) = (bandRealIntegral f : ℂ) := by
  rw [bandIntegral,bandRealIntegral,integral_complex_ofReal]
  push_cast
  rfl

theorem bandIntegral_mul_left (a : ℂ) (f : ℝ → ℂ) :
    bandIntegral (fun k => a * f k) = a * bandIntegral f := by
  rw [bandIntegral,bandIntegral,integral_const_mul,mul_div_assoc]

theorem bandIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hc : ∀ i ∈ s, Continuous (f i)) :
    bandIntegral (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, bandIntegral (f i) := by
  unfold bandIntegral
  rw [integral_finsetSum s (fun i hi => (hc i hi).integrableOn_Ioc),Finset.sum_div]

theorem continuous_phase (x : ℤ) : Continuous (fun k => phase k x) := by
  unfold phase
  fun_prop

theorem continuous_bandPolynomial (D : Finset ℤ) (v : ℤ → ℂ) : Continuous (bandPolynomial D v) :=
  continuous_finsetSum D fun i _ => (continuous_phase i).const_mul _

theorem phase_neg_momentum (k : ℝ) (x : ℤ) : phase (-k) x = phase k (-x) := by
  simp only [phase,Complex.ofReal_neg,Int.cast_neg,neg_mul,mul_neg]

theorem bandIntegral_phase (x : ℤ) :
    bandIntegral (fun k => phase k x) = if x = 0 then 1 else 0 := by
  by_cases hx : x = 0
  · subst x
    have hp := Real.pi_pos
    simp only [bandIntegral,phase_zero_right,ite_true,setIntegral_const,volume_real_Ioc,
      max_eq_left (by linarith : 0 ≤ π - -π),Complex.real_smul,mul_one]
    rw [show π - -π = 2*π by ring,Complex.ofReal_mul,Complex.ofReal_ofNat,
      div_self (by exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hp.ne'))]
  · have hn : Complex.I * (x:ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hx)
    have he : Complex.exp (Complex.I * (x:ℂ) * π) =
        Complex.exp (Complex.I * (x:ℂ) * ((-π:ℝ):ℂ)) := by
      rw [← one_mul (Complex.exp (Complex.I * (x:ℂ) * ((-π:ℝ):ℂ))),
        ← Complex.exp_int_mul_two_pi_mul_I x, ← Complex.exp_add,Complex.ofReal_neg]
      congr 1
      ring
    have hm : (fun k : ℝ => phase k x) = fun k : ℝ =>
        Complex.exp (Complex.I * (x:ℂ) * k) := by
      ext k
      rw [phase,mul_right_comm]
    rw [ite_eq_right hx,hm,bandIntegral,← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] :
      -π ≤ π),integral_exp_mul_complex hn,he,sub_self,zero_div,zero_div]

end Hubbard.Line