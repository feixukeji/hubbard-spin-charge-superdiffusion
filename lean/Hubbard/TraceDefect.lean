module

public import Hubbard.TraceDefectFlow
public import Hubbard.TraceTurnBound
public import Hubbard.SphereAngleIntegral

/-!
# Mean defect after an independent final interval

Angular mixing gives a uniform negative moment for the projection of
the image of the first row. Young's inequality controls the product
with the matrix norm without any independence between these two factors.
The inverse initial row length stays outside the integral.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceRank
open Sphere TraceBrownian TraceSystem

def invSize (g : Mat) : ℝ := (Real.sqrt (sizeSq g))⁻¹

theorem invSize_nonneg (g : Mat) : 0 ≤ invSize g :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem defect_eq_invSize (g h : Mat) : defect g h = 2 * invSize g * ‖h‖ := by
  rw [defect, invSize, div_eq_mul_inv]
  ring

theorem measurable_proj_flow (g : Mat) (v : Direction) (b : ℝ) :
    Measurable (fun ω => proj (angle g (flow 1 b ω)) v) :=
  Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_U (first g) v b))

/-- The projection stays in `(0,1]` almost surely, with the same negative
moment bound for all initial matrices, terminal directions and times. -/
theorem proj_flow_bound :
    ∃ L > (0 : ℝ), ∀ g : Mat, g.det = 1 → ∀ v : Direction, unit v → ∀ b : ℝ, 1 ≤ b →
      let p := fun ω => proj (angle g (flow 1 b ω)) v
      (∀ᵐ ω ∂prob, 0 < p ω ∧ p ω ≤ 1) ∧
      Integrable (fun ω => (p ω^2)^(-(3/4 : ℝ))) prob ∧
      (∫ ω, (p ω^2)^(-(3/4 : ℝ)) ∂prob) ≤ L := by
  obtain ⟨L, hL, h⟩ := angular_mixing
  refine ⟨L, hL, ?_⟩
  intro g hg v hv b hb
  obtain ⟨hlt, hm, he, _⟩ := h (first g) (first_ne hg) v hv b hb
  have hu := ae_unit_direction (first_ne hg) (zero_le_one.trans hb)
  have hpow : (fun ω => (proj (angle g (flow 1 b ω)) v ^ 2)^(-(3/4 : ℝ))) =ᵐ[prob]
      (fun ω => (1 - U (first g) v b ω)^(-(3/4 : ℝ))) := by
    filter_upwards [hu] with ω hω
    exact congrArg (fun a : ℝ => a^(-(3/4 : ℝ))) (proj_norm hω hv)
  refine ⟨?_, (memLp_one_iff_integrable.mp hm).congr hpow.symm,
    (integral_congr_ae hpow).le.trans he⟩
  filter_upwards [hlt, hu] with ω hlt' hω
  exact ⟨Real.sqrt_pos.mpr (sub_pos.mpr hlt'), proj_le_one hω hv⟩

private theorem norm_div_proj {b L : ℝ} (hb : 1 ≤ b) {p : Ω → ℝ} (hm : Measurable p)
    (hp : ∀ᵐ ω ∂prob, 0 < p ω ∧ p ω ≤ 1)
    (hi : Integrable (fun ω => (p ω^2)^(-(3/4 : ℝ))) prob)
    (he : (∫ ω, (p ω^2)^(-(3/4 : ℝ)) ∂prob) ≤ L) :
    Integrable (fun ω => ‖flow 1 b ω‖ * (p ω)⁻¹) prob ∧
    (∫ ω, ‖flow 1 b ω‖ * (p ω)⁻¹ ∂prob) ≤ 1 + 256 * Real.exp (288*b) + L := by
  have hf : Measurable (flow 1 b) := TraceReplica.measurable_atTime _ _ _
  have h₄ := integrable_norm_flow_four b
  have h₁ := (integrable_const (μ := prob) (1 : ℝ)).fun_add h₄
  have hle : ∀ᵐ ω ∂prob, ‖flow 1 b ω‖ * (p ω)⁻¹ ≤
      1 + ‖flow 1 b ω‖^4 + (p ω^2)^(-(3/4 : ℝ)) :=
    hp.mono fun _ hω => proj_young (norm_nonneg _) hω.1
  have hz : Integrable (fun ω => ‖flow 1 b ω‖ * (p ω)⁻¹) prob := by
    refine (h₁.fun_add hi).mono' (hf.norm.mul hm.inv).aestronglyMeasurable ?_
    filter_upwards [hp, hle] with ω hω h
    rwa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (inv_pos.mpr hω.1).le)]
  refine ⟨hz, (integral_mono_ae hz (h₁.fun_add hi) hle).trans ?_⟩
  rw [integral_add h₁ hi, integral_add (integrable_const _) h₄]
  exact add_le_add (add_le_add (by simp [measureReal_def]) (integral_norm_flow_four_le hb)) he

/-- Both singular integrals are controlled with one constant. The defect
estimate retains a single power of the inverse initial row length. -/
theorem defect_bound :
    ∃ C ≥ (1 : ℝ), ∀ g : Mat, g.det = 1 → ∀ v : Direction, unit v → ∀ b : ℝ, 1 ≤ b →
      let h := fun ω => flow 1 b ω
      let p := fun ω => proj (angle g (h ω)) v
      let Z := fun ω => defect g (h ω) * (p ω)⁻¹
      (∀ᵐ ω ∂prob, 0 < p ω ∧ p ω ≤ 1) ∧ Integrable Z prob ∧
      (∫ ω, Z ω ∂prob) ≤ C * Real.exp (C*b) * invSize g ∧
      Integrable (fun ω => (p ω^2)^(-(3/4 : ℝ))) prob ∧
      (∫ ω, (p ω^2)^(-(3/4 : ℝ)) ∂prob) ≤ C := by
  obtain ⟨L, hL, h⟩ := proj_flow_bound
  let C := 2 * (1 + 256 + L)
  have hC : 288 ≤ C := by unfold C; linarith
  refine ⟨C, by linarith, ?_⟩
  intro g hg v hv b hb
  obtain ⟨hp, hi, he⟩ := h g hg v hv b hb
  obtain ⟨hz, hz'⟩ := norm_div_proj hb (measurable_proj_flow g v b) hp hi he
  have hnum : 2 * (1 + 256 * Real.exp (288*b) + L) ≤ C * Real.exp (C*b) := by
    have hb₀ := zero_le_one.trans hb
    have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hC hb₀)
    have hu : 1 ≤ Real.exp (C*b) := Real.one_le_exp (mul_nonneg (by linarith) hb₀)
    change _ ≤ (2 * (1 + 256 + L)) * Real.exp (C*b)
    linarith only [hm, hu, mul_le_mul_of_nonneg_left hu hL.le]
  dsimp only
  simp only [defect_eq_invSize, mul_assoc (2 * invSize g)]
  refine ⟨hp, hz.const_mul (2 * invSize g), ?_, hi, he.trans (by unfold C; linarith)⟩
  rw [integral_const_mul, mul_comm 2 (invSize g), mul_assoc, mul_comm _ (invSize g)]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hz' (by norm_num : (0 : ℝ) ≤ 2)).trans hnum)
    (invSize_nonneg g)

end Hubbard.TraceRank
