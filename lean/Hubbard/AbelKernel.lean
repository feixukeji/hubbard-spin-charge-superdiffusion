module

public import Hubbard.Abel
public import Hubbard.Drude
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Laplace transform of the Green–Kubo kernel

The zero-frequency value is integrated separately. The uniform majorant
exp(-ε t) t² justifies changing the order of integration for every finite
spectral measure, including measures with an atom at zero.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace Hubbard

/-- Lorentz broadening without the normalization by π. -/
def lorentz (ε ω : ℝ) : ℝ := ε / (ε^2 + ω^2)

theorem lorentz_bounds {ε : ℝ} (hε : 0 < ε) (ω : ℝ) :
    0 < lorentz ε ω ∧ lorentz ε ω ≤ 1 / ε := by
  unfold lorentz
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) hε]
  nlinarith [sq_nonneg ω]

theorem integrable_lorentz {ε : ℝ} (hε : 0 < ε) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (lorentz ε) ν := by
  have hm : Measurable (lorentz ε) := by unfold lorentz; fun_prop
  refine (integrable_const (1 / ε)).mono' hm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (lorentz_bounds hε ω).1]
    exact (lorentz_bounds hε ω).2

theorem laplace_cosine {ε : ℝ} (hε : 0 < ε) (ω : ℝ) :
    IntegrableOn (fun t => Real.exp (-ε * t) * Real.cos (t * ω)) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), Real.exp (-ε * t) * Real.cos (t * ω)) = lorentz ε ω := by
  let z : ℂ := ⟨-ε, ω⟩
  have hz : z.re < 0 := neg_neg_of_pos hε
  have h := integrableOn_exp_mul_complex_Ioi hz 0
  have he (t : ℝ) : RCLike.re (Complex.exp (z * t)) =
      Real.exp (-ε * t) * Real.cos (t * ω) := by
    rw [RCLike.re_to_complex, Complex.exp_re, Complex.mul_re, Complex.mul_im]
    simp [z, mul_comm ω]
  constructor
  · simpa only [IntegrableOn, he] using Integrable.re h
  simp_rw [← he]
  rw [integral_re h, integral_exp_mul_complex_Ioi hz, RCLike.re_to_complex]
  simp [lorentz, Complex.div_re, Complex.normSq_apply, z, sq]

theorem laplace_square {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => Real.exp (-ε * t) * t^2) (Set.Ioi 0) ∧
    (∫ t in Set.Ioi (0:ℝ), Real.exp (-ε * t) * t^2) = 2 / ε^3 := by
  constructor
  · simpa only [Real.rpow_two, Real.rpow_one, mul_comm (Real.exp _)] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (s := 2) (p := 1) (by norm_num) one_pos hε
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num) hε
  have h3 : Real.Gamma 3 = 2 := by
    simp
  rw [show (3:ℝ) - 1 = 2 by norm_num, h3, show (3:ℝ) = (3:ℕ) by norm_num,
    Real.rpow_natCast] at h
  simp_rw [Real.rpow_two, ← neg_mul, mul_comm _ (Real.exp _)] at h
  rw [h]
  ring

theorem laplace_kernel {ε : ℝ} (hε : 0 < ε) (ω : ℝ) :
    ε^2 * (∫ t in Set.Ioi (0:ℝ), Real.exp (-ε * t) * kernel t ω) = 2 * lorentz ε ω := by
  by_cases hw : ω = 0
  · subst ω
    simp only [kernel, ite_true, (laplace_square hε).2, lorentz, zero_pow (by decide : 2 ≠ 0),
      add_zero]
    field_simp
  have hk (t : ℝ) : Real.exp (-ε * t) * kernel t ω =
      2 / ω^2 * (Real.exp (-ε*t) - Real.exp (-ε*t) * Real.cos (t*ω)) := by
    rw [kernel, ite_eq_right hw]
    ring
  simp_rw [hk]
  rw [integral_const_mul, integral_sub (integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) 0)
    (laplace_cosine hε ω).1, (laplace_cosine hε ω).2,
    integral_exp_mul_Ioi (neg_neg_of_pos hε), mul_zero, Real.exp_zero, lorentz]
  have hd : 0 < ε^2 + ω^2 := by positivity
  field_simp
  ring


theorem integrable_laplace_kernel {ε : ℝ} (hε : 0 < ε)
    (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Integrable (fun p : ℝ × ℝ => Real.exp (-ε * p.1) * kernel p.1 p.2)
      ((volume.restrict (Set.Ioi 0)).prod ν) := by
  have hm : Measurable (fun p : ℝ × ℝ => kernel p.1 p.2) := by
    unfold kernel
    exact Measurable.ite (measurable_snd (measurableSet_singleton 0))
      (measurable_fst.pow_const _)
      ((measurable_const.mul (measurable_const.sub
        (Real.continuous_cos.measurable.comp (measurable_fst.mul measurable_snd)))).div
          (measurable_snd.pow_const _))
  refine (Integrable.comp_fst (laplace_square hε).1 ν).mono'
    (Measurable.aestronglyMeasurable (Measurable.mul (by fun_prop) hm)) ?_
  exact Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (Real.exp_pos _).le (kernel_bounds _ _).1)]
    exact mul_le_mul_of_nonneg_left (kernel_bounds _ _).2 (Real.exp_pos _).le

namespace SpectralRepresentation

variable {D : ℝ → ℝ} (h : SpectralRepresentation D)

private theorem laplace_repr (ε t : ℝ) (ht : 0 < t) :
    Real.exp (-ε*t) * tD D t =
      ∫ ω, Real.exp (-ε*t) * kernel t ω ∂h.measure := by
  rw [h.representation t ht, integral_const_mul]

include h in
theorem laplace_integrable {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => Real.exp (-ε * t) * tD D t) (Set.Ioi 0) := by
  let := h.finite
  exact IntegrableOn.congr_fun (integrable_laplace_kernel hε h.measure).integral_prod_left
    (fun t ht => (h.laplace_repr ε t ht).symm) measurableSet_Ioi

theorem abel_eq {ε : ℝ} (hε : 0 < ε) :
    abel D ε = 2 * ∫ ω, lorentz ε ω ∂h.measure := by
  let := h.finite
  rw [abel, setIntegral_congr_fun measurableSet_Ioi (fun t ht => h.laplace_repr ε t ht),
    integral_integral_swap (integrable_laplace_kernel hε h.measure), ← integral_const_mul,
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (laplace_kernel hε))

end SpectralRepresentation
end Hubbard
