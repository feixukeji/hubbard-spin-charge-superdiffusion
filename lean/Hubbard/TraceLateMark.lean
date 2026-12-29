module

public import Hubbard.TraceRankDecay

/-! # The short terminal piece of the quadratic Brownian mark -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
namespace Hubbard.TraceRank
open Sphere TraceBrownian TraceSystem TraceReplica Real

def markedDiff (r : ℝ) := ∫ ω, hermite ω * diff (flow r 1 ω) ∂prob
def correctionA (w : Ω × Ω) := m w.2 ^ 2 - m w.1 ^ 2
def correctionB (w : Ω × Ω) := m w.1 * m w.2
def late (r : ℝ) (w : Ω × Ω) := (1/r)*correctionA w +
  (2*√(r^2-r)*√r/r^2)*correctionB w

theorem correction_mem :
    MemLp correctionA 2 joint ∧ MemLp correctionB 2 joint := by
  have h : AllMoments prob (fun _ : Unit => m) :=
    AllMoments.fixed fun _ _ => memLp_m (by finiteness)
  have h₁ : AllMoments joint (fun _ : Unit => fun w => m w.1) := h.fst
  have h₂ : AllMoments joint (fun _ : Unit => fun w => m w.2) := h.snd
  have ha := ((h₂.pow 2).sub (h₁.pow 2)).mem () 1 le_rfl
  have hb := (h₁.mul h₂).mem () 1 le_rfl
  norm_num at ha hb
  exact ⟨ha,hb⟩

theorem late_mem (r : ℝ) : MemLp (late r) 2 joint :=
  (correction_mem.1.const_mul _).add (correction_mem.2.const_mul _)

theorem late_limit : Tendsto (fun r => lpNorm (late r) 2 joint) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun r : ℝ => 1/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h₂ : Tendsto (fun r : ℝ => 2/√r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have he := (h₁.mul_const (lpNorm correctionA 2 joint)).add
    (h₂.mul_const (lpNorm correctionB 2 joint))
  rw [zero_mul,zero_mul,zero_add] at he
  refine squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg) ?_ he
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  let c := 2*√(r^2-r)*√r/r^2
  have hc : c ≤ 2/√r := by
    rw [le_div_iff₀ (by positivity : 0 < √r)]
    unfold c
    rw [div_mul_eq_mul_div,mul_assoc (2 * _),← sq,Real.sq_sqrt hr.le,div_le_iff₀ (by positivity)]
    have hs := Real.sqrt_le_iff.mpr (show 0 ≤ r ∧ r^2-r ≤ r^2 from ⟨hr.le,by linarith⟩)
    nlinarith [mul_le_mul_of_nonneg_right hs hr.le]
  change lpNorm ((1/r) • correctionA + c • correctionB) 2 joint ≤ _
  refine (lpNorm_add_le (correction_mem.1.const_smul _) (by norm_num)).trans ?_
  rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnNorm,coe_nnNorm,Real.norm_of_nonneg
    (by positivity : 0 ≤ 1/r),Real.norm_of_nonneg (by unfold c; positivity : 0 ≤ c)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc lpNorm_nonneg)

theorem mark_decomposition {r : ℝ} (hr : 1 ≤ r) (w : Ω × Ω) :
    ((markTime (r^2-r) w.1 + markTime r w.2)/r)^2-1 = hermite w.1 + late r w := by
  have hr' := zero_lt_one.trans_le hr
  have hs : 0 ≤ r^2-r := by nlinarith
  unfold hermite late correctionA correctionB markTime
  rw [div_pow,add_sq,mul_pow,mul_pow,Real.sq_sqrt hs,Real.sq_sqrt hr'.le]
  field_simp
  ring

def pairDiff (r : ℝ) (w : Ω × Ω) := diff (tail (r^2-r) w.1 * tail r w.2)

theorem pair_law {r : ℝ} (hr : 1 ≤ r) :
    IdentDistrib (fun ω => diff (tail (r^2) ω)) (pairDiff r) prob joint := by
  have hs : 0 ≤ r^2-r := by nlinarith
  have he := times_law hs (zero_le_one.trans hr)
  rw [sub_add_cancel] at he
  exact he.comp measurable_diff

theorem pair_mem {r : ℝ} (hr : 1 ≤ r) : MemLp (pairDiff r) 2 joint := by
  refine (pair_law hr).memLp_snd ?_
  have he := (diff_moments (r^2)).mem () 1 le_rfl
  norm_num at he
  exact he

theorem markedDiff_decomp {r : ℝ} (hr : 1 ≤ r) :
    markedDiff r =
      (∫ ω, hermite ω * expectation diff (tail (r^2-r) ω) r ∂prob) +
      (∫ w, late r w * pairDiff r w ∂joint) := by
  have hr' := zero_lt_one.trans_le hr
  have hs : 0 ≤ r^2-r := by nlinarith
  have he := flow_law 1 hs hr'.le
  rw [sub_add_cancel] at he
  have hm : Measurable (fun z : Mat × ℝ => ((z.2/r)^2-1)*diff z.1) := by fun_prop
  have ho := (he.comp hm).integral_eq
  have hx (ω : Ω) : markTime (r^2) ω / r = m ω := by
    rw [markTime,Real.sqrt_sq hr'.le,mul_div_cancel_left₀ _ hr'.ne']
  have hu : markedDiff r =
      ∫ w : Ω × Ω, (hermite w.1 + late r w) * pairDiff r w ∂joint := by
    simp only [Function.comp_apply,hx,mark_decomposition hr] at ho
    rw [markedDiff,← tail_eq r hr'.le]
    exact ho
  obtain ⟨hi,hv⟩ := weighted_integral measurable_diff diff_moments hs hr'.le memLp_hermite
  have hj : Integrable (fun w => late r w * pairDiff r w) joint :=
    (late_mem r).integrable_mul (pair_mem hr)
  have hi' : Integrable (fun w => hermite w.1 * pairDiff r w) joint := hi
  rw [hu,← hv]
  simp_rw [add_mul]
  exact integral_add hi' hj

theorem markedDiff_limit : Tendsto markedDiff atTop (𝓝 0) := by
  obtain ⟨C,hc,h⟩ := diff_four
  obtain ⟨A,_,D,_,hd⟩ := block_decay
  have he := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul D).const_mul
    (lpNorm hermite 2 prob)).add (late_limit.mul_const C)
  simp only [mul_zero,zero_mul,zero_add] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (A+1)] with r hr hr'
  have hs : A*r ≤ r^2-r := by nlinarith
  obtain ⟨hi,hi',_⟩ := hd r hr _ hs
  obtain ⟨hm,hb⟩ := h (r^2) (one_le_pow₀ hr)
  have hn : lpNorm (pairDiff r) 2 joint ≤ C := by
    rw [← toReal_eLpNorm,← (pair_law hr).eLpNorm_eq]
    exact (TraceLp.lower hm (by norm_num : (2:ℝ≥0∞) ≤ 4)).trans hb
  rw [Real.norm_eq_abs,markedDiff_decomp hr]
  exact (abs_add_le ..).trans (add_le_add
    ((TraceLp.cauchy memLp_hermite hi).trans (mul_le_mul_of_nonneg_left hi' lpNorm_nonneg))
    ((joint_cauchy (late_mem r) (pair_mem hr)).trans (mul_le_mul_of_nonneg_left hn lpNorm_nonneg)))

end Hubbard.TraceRank
