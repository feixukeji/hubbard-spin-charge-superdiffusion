module

public import Hubbard.TraceRankIntegral

/-! # Conditional expectation and fourth moment in the final interval -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceRank
open Sphere TraceBrownian TraceSystem Real

private theorem log_error_integral {F Z : Ω → ℝ} (hm : Measurable F)
    (hi : Integrable Z prob) (hb : ∀ᵐ w ∂prob, |F w| ≤ 2*Z w ∧ F w ^ 4 ≤ 768*Z w) :
    Integrable F prob ∧ |∫ w, F w ∂prob| ≤ 2*(∫ w, Z w ∂prob) ∧
    Integrable (fun w => F w ^ 4) prob ∧
    (∫ w, F w ^ 4 ∂prob) ≤ 768*(∫ w, Z w ∂prob) := by
  have h₁ : ∀ᵐ w ∂prob, ‖F w‖ ≤ 2*Z w := hb.mono fun _ h => h.1
  have h₂ : ∀ᵐ w ∂prob, ‖F w ^ 4‖ ≤ 768*Z w :=
    hb.mono fun _ h => (Real.norm_of_nonneg (by positivity)).le.trans h.2
  have hf := (hi.const_mul 2).mono' hm.aestronglyMeasurable h₁
  have hp := (hi.const_mul 768).mono' (hm.pow_const _).aestronglyMeasurable h₂
  refine ⟨hf,?_,hp,?_⟩
  · exact (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hf.norm (hi.const_mul _) h₁).trans_eq (integral_const_mul ..))
  · exact (integral_mono_ae hp (hi.const_mul _) (hb.mono fun _ h => h.2)).trans_eq
      (integral_const_mul ..)

variable {g : Mat} {b : ℝ}

theorem diff_block (hg : g.det = 1) (hb : 1 ≤ b)
    (h : ∀ v, unit v → (∀ᵐ ω ∂prob, 0 < pr g v b ω) ∧ Integrable (err g v b) prob) :
    let L := (∫ ω, err g (axis g) b ω ∂prob) + (∫ ω, err g pole b ω ∂prob)
    |expectation diff g b| ≤ 2*L + 8 * exp 1 * exp (-b) ∧
    Integrable (fun ω => diff (g * tail b ω) ^ 4) prob ∧
    (∫ ω, diff (g * tail b ω) ^ 4 ∂prob) ≤ 64*(768*L + 2 * angleLogCost^4) := by
  obtain ⟨hp,hi⟩ := h _ (axis_unit g)
  obtain ⟨hq,hj⟩ := h _ pole_unit
  obtain ⟨h₁,e₁,j₁,l₁⟩ := log_error_integral (measurable_traceErr g b) hi
    (((ae_tail_det hb).and hp).mono fun _ hw => traceErr_bound hg hw.1 hw.2)
  obtain ⟨h₂,e₂,j₂,l₂⟩ := log_error_integral (measurable_colErr g b) hj
    (((ae_tail_det hb).and hq).mono fun _ hw => colErr_bound hg hw.1 hw.2)
  obtain ⟨h₃,e₃,j₃,l₃⟩ := logPr_estimate hg (axis_unit g) hb
  obtain ⟨h₄,e₄,j₄,l₄⟩ := logPr_estimate hg pole_unit hb
  let F := fun ω => diff (g * tail b ω)
  let X := fun ω => traceErr g (tail b ω)
  let Y := fun ω => colErr g (tail b ω)
  let Z := logPr g (axis g) b
  let W := logPr g pole b
  have hf (ω) : F ω = X ω-Y ω+(Z ω-W ω) := diff_eq _ _
  have e : (∫ ω, F ω ∂prob) = (∫ ω, X ω ∂prob) - (∫ ω, Y ω ∂prob) +
      ((∫ ω, Z ω ∂prob) - (∫ ω, W ω ∂prob)) := by
    rw [funext hf]
    have hxy : Integrable (fun ω => X ω - Y ω) prob := h₁.sub h₂
    have hzw : Integrable (fun ω => Z ω - W ω) prob := h₃.sub h₄
    rw [integral_add hxy hzw,integral_sub h₁ h₂,integral_sub h₃ h₄]
  have hv : Integrable (fun ω => 64 * (X ω ^ 4 + Y ω ^ 4 + (Z ω ^ 4 + W ω ^ 4))) prob :=
    ((j₁.fun_add j₂).fun_add (j₃.fun_add j₄)).const_mul _
  have hl : ∀ᵐ ω ∂prob, ‖F ω ^ 4‖ ≤ 64 * (X ω ^ 4 + Y ω ^ 4 + (Z ω ^ 4 + W ω ^ 4)) := by
    filter_upwards with ω
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ F ω ^ 4),hf]
    exact fourth_four .. 
  have hm : Measurable F := measurable_diff.comp (measurable_const.mul (tail_measurable _))
  have hF := hv.mono' (hm.pow_const _).aestronglyMeasurable hl
  refine ⟨?_,hF,?_⟩
  · dsimp only [expectation]
    change |∫ ω, F ω ∂prob| ≤ _
    rw [e]
    unfold X Y Z W
    rw [abs_le] at e₁ e₂ e₃ e₄ ⊢
    constructor <;> linarith
  · refine (norm_integral_le_integral_norm (fun ω => F ω ^ 4) (μ := prob) |>
      (le_trans (le_abs_self _))).trans ((integral_mono_ae hF.norm hv hl).trans ?_)
    unfold X Y Z W
    rw [integral_const_mul,integral_add (j₁.fun_add j₂) (j₃.fun_add j₄),
      integral_add j₁ j₂,integral_add j₃ j₄]
    linarith

theorem rotation_block (hg : g.det = 1) (hb : 1 ≤ b) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1)
    (hp : ∀ᵐ ω ∂prob, 0 < pr g (axis g) b ω ∧ pr g (axis g) b ω ≤ 1)
    (hi : Integrable (err g (axis g) b) prob) (hd : Integrable (density g (axis g) b) prob) :
    |expectation rotation g b| ≤ 4 * exp 1 * exp (-b) + 100 *
      (ε * (∫ ω, density g (axis g) b ω ∂prob) + (ε^4)⁻¹ * (∫ ω, err g (axis g) b ω ∂prob)) := by
  let v := axis g
  let T := angleRatio (first g) v b
  let G := fun ω => -(T ω)/4
  let F := fun ω => rotation (g * tail b ω)
  have hv := axis_unit g
  have hn := (ae_unit_direction (first_ne hg) (zero_le_one.trans hb))
  obtain ⟨hm,hq⟩ := sphere_moments (first_ne hg) hv hb
  have hu := hn.mono fun _ hw => gap_range hw hv
  have ht := hn.mono fun _ hw => transverse_bound hw hv
  have ht' : Integrable T prob := (angle_ratio_lp hb (measurable_U ..) hu hm
    (measurable_tangentValue ..) ht).1.integrable (ENNReal.one_le_ofReal.mpr (by norm_num))
  have hG : Integrable G prob := ht'.neg.div_const _
  have hG' : |∫ ω, G ω ∂prob| ≤ 4 * exp 1 * exp (-b) := by
    unfold G T angleRatio
    rw [integral_div,integral_neg,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith [angle_ratio_mean hb (measurable_U ..) hu hm (measurable_tangentValue ..) ht hq]
  have hF : Measurable F := measurable_rotation.comp (measurable_const.mul (tail_measurable _))
  have hbound := ((hd.const_mul ε).fun_add (hi.const_mul (ε^4)⁻¹)).const_mul 100
  have hdiff : ∀ᵐ ω ∂prob, ‖(F-G) ω‖ ≤
      100 * (ε * density g (axis g) b ω + (ε^4)⁻¹ * err g (axis g) b ω) := by
    filter_upwards [hp,ae_tail_det hb] with ω hp hh
    have ht := turn_error (magnitude_pos hg hh) hp.1 hp.2 (defect_nonneg g (tail b ω))
      (magnitude_defect hg hh) he he' (lead_norm hg hh) (turn_norm ..) (trace_le hg _)
      (tangent_le hg _)
    rw [lead_rotation hg hh hp.1,mul_assoc (ε^4)⁻¹] at ht
    exact ht
  have hi' := hbound.mono' (hF.aestronglyMeasurable.sub hG.aestronglyMeasurable) hdiff
  have heq : expectation rotation g b = (∫ ω, G ω ∂prob) + (∫ ω, (F-G) ω ∂prob) := by
    rw [← integral_add hG hi']
    exact integral_congr_ae (ae_of_all _ fun ω => (add_sub_cancel (G ω) (F ω)).symm)
  rw [heq]
  refine (abs_add_le ..).trans (add_le_add hG' ((norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hi'.norm hbound hdiff).trans_eq ?_)))
  rw [integral_const_mul,integral_add (hd.const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul]

end Hubbard.TraceRank
