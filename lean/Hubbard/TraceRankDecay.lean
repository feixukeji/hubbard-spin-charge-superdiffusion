module

public import Hubbard.TraceRankMoments
public import Hubbard.TraceDefect

/-! # Averaging the short terminal interval over a long initial product -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceRank
open Sphere TraceBrownian TraceSystem Real

variable {s b : ℝ}

@[fun_prop] theorem measurable_invSize : Measurable invSize := measurable_sizeSq.sqrt.inv

theorem invSize_sq (g : Mat) : invSize g ^ 2 = (sizeSq g)⁻¹ := by
  have h : 0 ≤ sizeSq g := by rw [sizeSq_eq]; positivity
  rw [invSize,inv_pow,Real.sq_sqrt h]

theorem invSize_norm (hs : 0 ≤ s) :
    MemLp (fun ω => invSize (tail s ω)) 2 prob ∧
    lpNorm (fun ω => invSize (tail s ω)) 2 prob = exp (-s/4) := by
  have h := (allMoments_sqLen_inv (tail_moments s)
    (fun _ => ae_det_flow 1 hs) e₀ e₀_ne).2.integrable ()
  have hi : MemLp (fun ω => invSize (tail s ω)) 2 prob := by
    apply (memLp_two_iff_integrable_sq
      (measurable_invSize.comp (tail_measurable _)).aestronglyMeasurable).mpr
    change Integrable (fun ω => invSize (tail s ω)^2) prob
    simp_rw [invSize_sq]
    exact h
  refine ⟨hi,(sq_eq_sq₀ lpNorm_nonneg (exp_pos _).le).mp ?_⟩
  rw [lpNorm_two_sq hi]
  change (∫ ω, invSize (tail s ω)^2 ∂prob) = _
  simp_rw [invSize_sq]
  unfold tail
  rw [sizeSq_inverse 1 hs,← exp_nat_mul]
  congr 1
  push_cast
  ring

theorem invSize_integral (hs : 0 ≤ s) :
    (∫ ω, invSize (tail s ω) ∂prob) ≤ 1 := by
  obtain ⟨hi,he⟩ := invSize_norm hs
  have hh := TraceLp.lower hi (by norm_num : (1:ENNReal) ≤ 2)
  rw [he,lpNorm_one_eq_integral_norm hi.aestronglyMeasurable] at hh
  simp_rw [Real.norm_of_nonneg (invSize_nonneg _)] at hh
  exact hh.trans (Real.exp_le_one_iff.mpr (by linarith))

theorem diff_four :
    ∃ C > (0:ℝ), ∀ t : ℝ, 1 ≤ t → MemLp (fun ω => diff (tail t ω)) 4 prob ∧
      lpNorm (fun ω => diff (tail t ω)) 4 prob ≤ C := by
  obtain ⟨C,hc,h⟩ := defect_bound
  let D := 64*(768*(2*C*exp C) + 2*angleLogCost^4)
  have hd : 0 < D := by have := zero_lt_one.trans_le hc; unfold D; positivity
  refine ⟨D+1,by positivity,fun t ht => ?_⟩
  have hi : MemLp (fun ω => diff (tail t ω)) 4 prob := by
    have h' := (diff_moments t).mem () 2 (by decide)
    norm_num at h'
    exact h'
  refine ⟨hi,?_⟩
  suffices he : lpNorm (fun ω => diff (tail t ω)) 4 prob ^ 4 ≤ D by
    by_cases hle : lpNorm (fun ω => diff (tail t ω)) 4 prob ≤ 1
    · linarith
    exact ((le_self_pow₀ (le_of_not_ge hle) (by decide : 4 ≠ 0)).trans he).trans (by linarith)
  rw [lpNorm_four_pow hi]
  let s := t-1
  have hs : 0 ≤ s := sub_nonneg.mpr ht
  have hl : ProbabilityTheory.IdentDistrib (tail t) (fun w : Ω × Ω => tail s w.1 * tail 1 w.2)
      prob joint := by simpa only [s,sub_add_cancel] using times_law hs zero_le_one
  have hp : Integrable (fun ω => diff (tail t ω)^4) prob := ((diff_moments t).pow 4).integrable ()
  have hl' := hl.comp (measurable_diff.pow_const (4:ℕ))
  have hq : Integrable (fun w : Ω × Ω => diff (tail s w.1 * tail 1 w.2) ^ 4) joint :=
    hl'.integrable_snd hp
  refine hl'.integral_eq.le.trans ?_
  change (∫ w : Ω × Ω, diff (tail s w.1 * tail 1 w.2) ^ 4 ∂joint) ≤ _
  rw [integral_prod _ hq]
  let K := 64 * (768*(2*C*exp C))
  let B := 64 * (2 * angleLogCost^4)
  have hk : 0 ≤ K := by have := zero_lt_one.trans_le hc; unfold K; positivity
  have hu := ((invSize_norm hs).1.integrable (by norm_num)).const_mul K
  refine (integral_mono_ae hq.integral_prod_left (hu.fun_add (integrable_const B)) ?_).trans ?_
  · filter_upwards [ae_det_flow 1 hs] with ω hg
    change (tail s ω).det = 1 at hg
    have H (v : Direction) (hv : unit v) := h _ hg v hv 1 le_rfl
    have hx := (diff_block hg le_rfl (fun v hv =>
      ⟨(H v hv).1.mono fun _ hw => hw.1,(H v hv).2.1⟩)).2.2
    have H' (v : Direction) (hv : unit v) :
        (∫ η, err (tail s ω) v 1 η ∂prob) ≤ C * exp C * invSize (tail s ω) := by
      simpa only [mul_one,err,pr,tail] using (H v hv).2.2.1
    refine hx.trans ?_
    unfold K B
    linarith only [H' _ (axis_unit (tail s ω)),H' _ pole_unit]
  rw [integral_add hu (integrable_const _),integral_const_mul,integral_const]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  refine (add_le_add (mul_le_of_le_one_right hk (invSize_integral hs)) le_rfl).trans_eq ?_
  unfold K B D
  ring

@[fun_prop] theorem measurable_expectation {F : Mat → ℝ} (hF : Measurable F) (b : ℝ) :
    Measurable (fun g => expectation F g b) :=
  (hF.comp (show Measurable (fun p : Mat × Ω => p.1 * tail b p.2)
    by fun_prop)).stronglyMeasurable.integral_prod_right'.measurable

private theorem conditional_norm {F : Mat → ℝ} (hF : Measurable F)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : ∀ g : Mat, g.det = 1 → |expectation F g b| ≤ A + B * invSize g) :
    MemLp (fun ω => expectation F (tail s ω) b) 2 prob ∧
    lpNorm (fun ω => expectation F (tail s ω) b) 2 prob ≤ A+B*exp (-s/4) := by
  have hi := (invSize_norm hs).1
  have hu := (memLp_const (μ := prob) (p := 2) A).add (hi.const_smul B)
  have hm := ((measurable_expectation hF b).comp (tail_measurable s)).aestronglyMeasurable
    (μ := prob)
  have he : ∀ᵐ ω ∂prob, ‖expectation F (tail s ω) b‖ ≤
      ((fun _ : Ω => A) + B • (fun ω => invSize (tail s ω))) ω :=
    (ae_det_flow 1 hs).mono fun _ hg => h _ hg
  refine ⟨hu.mono' hm he,(TraceLp.mono hm hu he).trans
    ((lpNorm_add_le (memLp_const _) (by norm_num)).trans_eq ?_)⟩
  rw [lpNorm_const_smul,coe_nnNorm,lpNorm_const' (by norm_num) (by finiteness),(invSize_norm hs).2]
  simp [measureReal_def,Real.norm_of_nonneg hA,Real.norm_of_nonneg hB]

theorem block_decay :
    ∃ A ≥ (1:ℝ), ∃ D > (0:ℝ), ∀ b : ℝ, 1 ≤ b → ∀ s : ℝ, A*b ≤ s →
      MemLp (fun ω => expectation diff (tail s ω) b) 2 prob ∧
      lpNorm (fun ω => expectation diff (tail s ω) b) 2 prob ≤ D * exp (-b) ∧
      MemLp (fun ω => expectation rotation (tail s ω) b) 2 prob ∧
      lpNorm (fun ω => expectation rotation (tail s ω) b) 2 prob ≤ D * exp (-b) := by
  obtain ⟨C,hc,h⟩ := defect_bound
  have hc' := zero_lt_one.trans_le hc
  refine ⟨4*(C+5),by linarith,8*exp 1 + 200*C,by positivity,?_⟩
  intro b hb s hs
  have hs' : 0 ≤ s := le_trans (by positivity) hs
  have he : exp (-b) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hx : exp (C*b) * exp (-s/4) ≤ exp (-b) := by
    rw [← exp_add,exp_le_exp]; linarith
  have hy : (exp (-b)^4)⁻¹ * exp (C*b) * exp (-s/4) ≤ exp (-b) := by
    rw [← exp_nat_mul,← exp_neg,← exp_add,← exp_add,exp_le_exp]
    push_cast
    linarith
  have hd (g : Mat) (hg : g.det = 1) :
      |expectation diff g b| ≤ 8*exp 1*exp (-b) + 4*C*exp (C*b) * invSize g := by
    have H (v : Direction) (hv : unit v) := h _ hg v hv b hb
    have h' := (diff_block hg hb (fun v hv =>
      ⟨(H v hv).1.mono fun _ hw => hw.1,(H v hv).2.1⟩)).1
    have H' (v : Direction) (hv : unit v) :
        (∫ η, err g v b η ∂prob) ≤ C * exp (C*b) * invSize g := (H v hv).2.2.1
    linarith only [h',H' _ (axis_unit g),H' _ pole_unit]
  have hr (g : Mat) (hg : g.det = 1) :
      |expectation rotation g b| ≤ (4*exp 1+100*C)*exp (-b) +
        100*C*(exp (-b)^4)⁻¹ * exp (C*b) * invSize g := by
    obtain ⟨hp,hi,hi',hj,hj'⟩ := h _ hg _ (axis_unit g) b hb
    have hi'' : (∫ η, err g (axis g) b η ∂prob) ≤ C * exp (C*b) * invSize g := hi'
    have hj'' : (∫ η, density g (axis g) b η ∂prob) ≤ C := hj'
    refine (rotation_block hg hb (exp_pos _) he hp hi hj).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hj'' (exp_pos (-b)).le,
      mul_le_mul_of_nonneg_left hi'' (by positivity : 0 ≤ (exp (-b)^4)⁻¹)]
  obtain ⟨hn,hn'⟩ := conditional_norm measurable_diff (by positivity) (by positivity) hs' hd
  obtain ⟨hm,hm'⟩ := conditional_norm measurable_rotation (by positivity) (by positivity) hs' hr
  refine ⟨hn,hn'.trans ?_,hm,hm'.trans ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hx hc'.le,
      mul_nonneg hc'.le (exp_pos (-b)).le]
  · linarith only [mul_le_mul_of_nonneg_left hy hc'.le,
      mul_nonneg (exp_pos 1).le (exp_pos (-b)).le]

end Hubbard.TraceRank
