module

public import Hubbard.SphereNormalize
public import Hubbard.SphereInverse

/-! # Direction and logarithmic stretch of a row along the common matrix process -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.Sphere
open TraceSystem TraceBrownian

variable {ι : Type*} (i : ι) (u : Row)

def row (x : State ι) := u ᵥ* x.1 i
def dir (x : State ι) := bloch (row i u x)
def lengthLog (x : State ι) := logLen (row i u x)

@[fun_prop] theorem measurable_sqLen : Measurable sqLen := by unfold sqLen; fun_prop
@[fun_prop] theorem measurable_logLen : Measurable logLen := by unfold logLen; fun_prop

@[fun_prop] theorem measurable_bloch : Measurable bloch := by
  apply measurable_pi_iff.mpr
  intro j
  fin_cases j <;> simp [bloch] <;> fun_prop

@[fun_prop] theorem measurable_row : Measurable (row i u) := by
  apply measurable_pi_iff.mpr
  intro j
  simp only [row,Matrix.vecMul,dotProduct]
  fun_prop

@[fun_prop] theorem measurable_dir : Measurable (dir i u) :=
  measurable_bloch.comp (measurable_row i u)

@[fun_prop] theorem measurable_lengthLog : Measurable (lengthLog i u) :=
  measurable_logLen.comp (measurable_row i u)

theorem ae_unit_dir (r : ι → ℝ) (hu : u ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂prob, unit (dir i u (state r t ω)) := by
  filter_upwards [ae_det_flow (r i) ht] with ω h
  refine unit_bloch (u := u ᵥ* flow (r i) t ω) ?_
  intro he
  have := sqLen_vecMul_pos _ _ h hu
  simp [he,sqLen] at this

theorem row_state (r : ι → ℝ) (t : ℝ) (ω : Ω) :
    row i u (state r t ω) = u ᵥ* flow (r i) t ω := rfl

theorem row_advance (r : ι → ℝ) {T : ℝ} (j : Clock T) (w : Ω × Ω) :
    row i u (advance r (time j) (delta j) w) =
      rowStep scale (fun l : Clock T => row i u ∘ state r (time l))
        (spectralD (TraceNodes.target (r i)) 0) (spectralV (TraceNodes.target (r i))) j w := by
  simp only [rowStep,Function.comp_apply,row_state,Matrix.vecMul_vecMul]
  rfl

theorem row_moments (r : ι → ℝ) (hu : u ≠ 0) (T : ℝ) :
    let x := fun j : Clock T => row i u ∘ state r (time j)
    let U := fun j : Clock T => row i u ∘ advance r (time j) (delta j)
    (∀ k : Fin 2, AllMoments prob (fun j ω => x j ω k)) ∧
    (∀ j, ∀ᵐ ω ∂prob, 0 < sqLen (x j ω)) ∧ (∀ j, ∀ᵐ w ∂joint, 0 < sqLen (U j w)) ∧
    AllMoments prob (fun j ω => (sqLen (x j ω))⁻¹) ∧
    AllMoments joint (fun j w => (sqLen (U j w))⁻¹) := by
  have ht (j : Clock T) : 0 ≤ time j ∧ time j ≤ max T 1 :=
    ⟨time_nonneg j,(time_le j).trans (le_max_left ..)⟩
  have hs (j : Clock T) : 0 ≤ delta j ∧ delta j ≤ max T 1 :=
    ⟨delta_nonneg j,(delta_le j).trans (le_max_right ..)⟩
  obtain ⟨hG,hdet⟩ := flow_moments (r i) ht
  obtain ⟨hH,hdet'⟩ := flow_mul_moments (r i) ht hs
  obtain ⟨hp,hi⟩ := allMoments_sqLen_inv hG hdet u hu
  obtain ⟨hp',hi'⟩ := allMoments_sqLen_inv hH hdet' u hu
  exact ⟨allMoments_vecMul_coord hG u,hp,hp',hi,hi'⟩

end Hubbard.Sphere
