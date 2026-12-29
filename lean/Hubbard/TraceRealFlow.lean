module

public import Hubbard.TraceReality
public import Hubbard.TraceDet

/-! # Special unitarity for all real spectral parameters and real drifts -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace Hubbard.TraceSystem
open TraceBrownian

theorem real_flow (x ξ : ℝ) :
    ∀ᵐ ω ∂prob, (G x ξ ω).det = 1 ∧ star (G x ξ ω) * G x ξ ω = 1 ∧
      ((tr x ξ ω).re : ℂ) = tr x ξ ω := by
  have hd : Reality.Symmetry Reality.swap id (spectralD x ξ) :=
    (Reality.drift_block ξ).smul (by simp)
  have hv (j) : Reality.Symmetry Reality.swap id (spectralV x j) :=
    (Reality.basis _).smul (Complex.conj_ofReal _)
  filter_upwards [hd.ae_solution hv,ae_det_G x ξ] with ω hs he
  change Reality.Symmetry Reality.swap id (G x ξ ω) at hs
  have ha : star (G x ξ ω) = (G x ξ ω).adjugate := by
    apply Matrix.ext
    intro i j
    rw [Matrix.star_apply,Complex.star_def,hs]
    fin_cases i <;> fin_cases j <;> simp [Reality.sign,Reality.swap,Matrix.adjugate_fin_two]
  refine ⟨he,by rw [ha,Matrix.adjugate_mul,he,one_smul],Complex.conj_eq_iff_re.mp ?_⟩
  simp only [tr,Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,map_add]
  rw [hs 0 0,hs 1 1]
  simp [Reality.sign,Reality.swap,add_comm]

end Hubbard.TraceSystem
