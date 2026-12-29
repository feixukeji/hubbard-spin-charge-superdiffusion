module

public import Hubbard.LineWard

/-!
# Integrated Ward identity

The interval integrals are oriented. The identity holds for every real
time, including negative times. The initial slope is kept pointwise since
it cancels only after summing against an even spatial weight.
-/

@[expose] public section
noncomputable section
open MeasureTheory intervalIntegral
namespace Hubbard.Line
variable (p : Model) (q : Channel) (x : ℤ)

private theorem ward_currentCorr_continuous : Continuous (fun s => (currentCorr p q x s).re) :=
  Complex.continuous_re.comp (continuous_currentCorr p q x)

private theorem constant_of_hasDerivAt_zero {f : ℝ → ℝ}
    (h : ∀ s, HasDerivAt f 0 s) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0

theorem lineCorr_deriv_integral (t : ℝ) :
    deriv (fun s => (lineCorr p q x s).re) t =
      deriv (fun s => (lineCorr p q x s).re) 0 +
      (∫ s in (0:ℝ)..t, (currentCorr p q (x-1) s).re) +
      (∫ s in (0:ℝ)..t, (currentCorr p q (x+1) s).re) -
      2 * (∫ s in (0:ℝ)..t, (currentCorr p q x s).re) := by
  let f : ℝ → ℝ := fun s => (lineCorr p q x s).re
  let c (y : ℤ) (s : ℝ) := (currentCorr p q y s).re
  let J (y : ℤ) (u : ℝ) := ∫ s in (0:ℝ)..u, c y s
  have hJ (y : ℤ) (u : ℝ) : HasDerivAt (J y) (c y u) u := by
    have h : Continuous (c y) := ward_currentCorr_continuous p q y
    exact integral_hasDerivAt_right (h.intervalIntegrable 0 u)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  have hz (u : ℝ) : HasDerivAt
      (fun s => deriv f s - (J (x-1) s + J (x+1) s - 2 * J x s)) 0 u := by
    refine ((lineCorr_re_second p q x u).sub
      (((hJ (x-1) u).add (hJ (x+1) u)).sub ((hJ x u).const_mul 2))).congr_deriv ?_
    exact sub_self _
  have h0 := constant_of_hasDerivAt_zero hz t
  have he (y : ℤ) : J y 0 = 0 := by simp [J]
  simp only [he, add_zero, mul_zero, sub_zero] at h0
  change deriv f t = deriv f 0 + J (x-1) t + J (x+1) t - 2 * J x t
  linarith

theorem lineCorr_dbl_eq (t : ℝ) :
    (lineCorr p q x t - lineCorr p q x 0).re =
      t * deriv (fun s => (lineCorr p q x s).re) 0 +
      dbl (fun s => (currentCorr p q (x-1) s).re) t +
      dbl (fun s => (currentCorr p q (x+1) s).re) t -
      2 * dbl (fun s => (currentCorr p q x s).re) t := by
  let f : ℝ → ℝ := fun s => (lineCorr p q x s).re
  let c (y : ℤ) (s : ℝ) := (currentCorr p q y s).re
  have h (y : ℤ) : Continuous (c y) := ward_currentCorr_continuous p q y
  have hz (u : ℝ) : HasDerivAt (fun s => f s -
      (s * deriv f 0 + dbl (c (x-1)) s + dbl (c (x+1)) s - 2 * dbl (c x) s)) 0 u := by
    have h₁ : HasDerivAt f (deriv f u) u := (lineCorr_re_deriv p q x u).differentiableAt.hasDerivAt
    refine (h₁.sub (((((hasDerivAt_id' u).mul_const (deriv f 0)).add
      (hasDerivAt_dbl (h (x-1)) u)).add (hasDerivAt_dbl (h (x+1)) u)).sub
      ((hasDerivAt_dbl (h x) u).const_mul 2))).congr_deriv ?_
    rw [one_mul]
    exact sub_eq_zero.mpr (lineCorr_deriv_integral p q x u)
  have h0 := constant_of_hasDerivAt_zero hz t
  have he (y : ℤ) : dbl (c y) 0 = 0 := by simp [dbl]
  simp only [he, zero_mul, add_zero, mul_zero, sub_zero] at h0
  rw [Complex.sub_re]
  change f t - f 0 = t * deriv f 0 + dbl (c (x-1)) t + dbl (c (x+1)) t - 2 * dbl (c x) t
  linarith

end Hubbard.Line
