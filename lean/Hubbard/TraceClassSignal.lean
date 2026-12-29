module

public import Hubbard.TraceDriftIdentity
public import Hubbard.TraceEarlyMark

/-! # Limit of the marked response of the logarithmic spectral trace -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Hubbard.TraceRank
open TraceBrownian TraceSystem TraceBudget TraceReplica Sphere Real

theorem markedTurn_limit : Tendsto markedTurn atTop (𝓝 0) := by
  obtain ⟨A,_,D,hD,hd⟩ := block_decay
  have he := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul
    (2 * lpNorm m 2 prob * D)
  simp only [pow_one,mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (A+1)] with r hr hr'
  have hr₀ : 0 ≤ r := by linarith
  have hh : r ≤ r^2/2 := by nlinarith
  have h := early_rotation (hr₀.trans hh) hr₀ hh
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  have hb := (hd r (by linarith) (r^2-r) (by nlinarith)).2.2.2
  have hm : lpNorm (markTime (r^2/2)) 2 prob ≤ r * lpNorm m 2 prob := by
    change lpNorm (√(r^2/2) • m) 2 prob ≤ _
    rw [lpNorm_const_smul,coe_nnNorm,Real.norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (sqrt_le_iff.mpr ⟨hr₀,by nlinarith⟩) lpNorm_nonneg
  exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hm (by norm_num)) hb lpNorm_nonneg
    (mul_nonneg (by norm_num) (mul_nonneg hr₀ lpNorm_nonneg))).trans_eq (by ring))

theorem response_limit : Tendsto signal atTop (𝓝 (2/3)) := by
  have h := (markedLog_limit.const_mul 2).sub (markedTurn_limit.const_mul 2)
  norm_num at h
  exact h.congr' ((eventually_gt_atTop (0:ℝ)).mono fun _ hr => (drift_identity hr).symm)

end Hubbard.TraceRank
