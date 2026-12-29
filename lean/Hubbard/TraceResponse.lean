module

public import Hubbard.TraceTest

/-! # Classical drift response and the single marked time -/

@[expose] public section
noncomputable section
namespace Hubbard.TraceSystem
open MeasureTheory TraceBrownian Finset
open RingSeries (admissible orient limitWord)
variable {ι : Type*} (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ)

def driftValue (ω : Ω) := deriv (fun ξ => poly s z q ξ ω) 0

theorem mixed_re (ξ : ℝ) (ω : Ω) : (mixed s z q ξ ω).re = m ω * poly s z q ξ ω := by
  simp [poly,mixed,Complex.mul_re]

theorem integral_mixed_real (ξ : ℝ) :
    (((∫ ω, mixed s z q ξ ω ∂prob).re:ℝ) : ℂ) = ∫ ω, mixed s z q ξ ω ∂prob := by
  have he := integral_re (integrable_mixed s z q ξ)
  simp only [RCLike.re_to_complex] at he
  rw [← he,← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [poly_real s z q ξ] with ω h
  rw [mixed_re,Complex.ofReal_mul,h]
  rfl

theorem pointValue_deriv (p : Line.Model) :
    HasDerivAt (fun t => ∫ ω, mixed s z q (t * response p) ω ∂prob)
      (RingSeries.pointValue (limitWord p) s z q) 0 := by
  let f := fun t : ℝ => ∫ ω, mixed s z q (t * response p) ω ∂prob
  let y := fun b : Bool => ∑ i ∈ s, (z i:ℂ) * limitWord p true (orient b (q i)) 1
  have h (b : Bool) : HasDerivAt f (y b) 0 := by
    unfold f y
    simp_rw [integral_mixed s z q b]
    exact HasDerivAt.fun_sum fun i _ => (moment_marked p _ 1 (by omega)).const_mul _
  have he : RingSeries.pointValue (limitWord p) s z q = y true := by
    change (2:ℂ)⁻¹ * ∑ b, y b = _
    rw [Fintype.sum_bool,(h false).unique (h true)]
    ring
  rw [he]
  exact h true

variable {s z q} {N : ℕ}

theorem mixed_deriv_re (ha : admissible N s z q) :
    ∀ᵐ ω ∂prob, (deriv (fun t => mixed s z q t ω) 0).re = m ω * driftValue s z q ω := by
  filter_upwards [(polyC_poly ha).deriv 0] with ω h
  have h₁ := h.const_mul (m ω:ℂ)
  have h₂ := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) h
  rw [driftValue,show deriv (fun t => mixed s z q t ω) 0 = _ from h₁.deriv,
    show deriv (fun t => poly s z q t ω) 0 = _ from h₂.deriv]
  simp [Complex.mul_re]

theorem mixed_deriv_integral (ha : admissible N s z q) :
    Integrable (fun ω => m ω * driftValue s z q ω) prob ∧
    HasDerivAt (fun t => ∫ ω, mixed s z q t ω ∂prob)
      ((∫ ω, m ω * driftValue s z q ω ∂prob:ℝ) : ℂ) 0 := by
  obtain ⟨hi,hd⟩ := (mixed_poly ha).integral_deriv (integrable_mixed s z q) 0
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hd
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) hr
  have he : (fun ω => (deriv (fun t => mixed s z q t ω) 0).re) =ᵐ[prob]
      (fun ω => m ω * driftValue s z q ω) := mixed_deriv_re ha
  refine ⟨hi.re.congr he,?_⟩
  have hv := integral_re hi
  simp only [RCLike.re_to_complex] at hv
  rw [← integral_congr_ae he,hv]
  change HasDerivAt (fun t => (((∫ ω, mixed s z q t ω ∂prob).re:ℝ):ℂ)) _ 0 at hc
  simp_rw [integral_mixed_real] at hc
  exact hc

theorem pointValue (p : Line.Model) (ha : admissible N s z q) :
    RingSeries.pointValue (limitWord p) s z q =
      ((response p * ∫ ω, m ω * driftValue s z q ω ∂prob : ℝ) : ℂ) := by
  have h : HasDerivAt (fun t : ℝ => t * response p) (response p) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (response p)
  have hd := (mixed_deriv_integral ha).2.scomp_of_eq (0:ℝ) h (by simp)
  rw [Complex.ofReal_mul,← Complex.real_smul]
  exact (pointValue_deriv s z q p).unique hd

theorem square_integrable (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ) :
    Integrable (fun ω => m ω ^ 2 * poly s z q 0 ω ^ 2) prob := by
  refine (integrable_square s z q 0).re.congr ?_
  filter_upwards [poly_real s z q 0] with ω h
  change (mixed s z q 0 ω ^ 2).re = _
  rw [mixed,← h,← Complex.ofReal_mul,← Complex.ofReal_pow,Complex.ofReal_re,mul_pow]

end Hubbard.TraceSystem
