module

public import Hubbard.TraceRankBlock

/-! # Integrability of the endpoint functions and their products -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Matrix Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceRank
open Sphere TraceBrownian TraceSystem TraceReplica Real

theorem traceLog_le (g : Mat) : ‖traceLog g‖ ≤ 2 * ‖g‖ := by
  have h := TraceLog.abs_H_sub_le g.trace 0
  rw [show TraceLog.H 0 = 0 by simp [TraceLog.H,TraceLog.argument],sub_zero,sub_zero] at h
  refine h.trans ?_
  rw [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.diag_apply,two_mul]
  exact (norm_add_le ..).trans (add_le_add (TraceTensor.norm_entry_le ..)
    (TraceTensor.norm_entry_le ..))

theorem rotation_le (g : Mat) : ‖rotation g‖ ≤ 2 * ‖g‖ := by
  refine (TraceLog.abs_vel_le ..).trans ?_
  rw [tangent_eq]
  refine (norm_add_le ..).trans ?_
  simp only [norm_mul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
  linarith [TraceTensor.norm_entry_le g 0 0,TraceTensor.norm_entry_le g 1 1,norm_nonneg g]

theorem colLog_le (g : Mat) : ‖colLog g‖ ≤ 2 * ‖g‖ := by
  have h := TraceLog.abs_H_sub_le (colLen g : ℂ) 0
  have hn : 0 ≤ colLen g := sqrt_nonneg _
  rw [show TraceLog.H 0 = 0 by simp [TraceLog.H,TraceLog.argument],sub_zero,sub_zero,
    TraceLog.H,TraceLog.argument,Complex.norm_real,Real.norm_of_nonneg hn] at h
  refine h.trans (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  have he i := pow_le_pow_left₀ (norm_nonneg _) (TraceTensor.norm_entry_le g i 0) 2
  nlinarith [he 0,he 1]

theorem obs_moments {α J : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {X : J → α → Mat} (h : AllMoments μ X) {F : Mat → ℝ} (hF : Measurable F)
    (hb : ∀ g, ‖F g‖ ≤ 2 * ‖g‖) : AllMoments μ (fun j ω => F (X j ω)) := by
  refine ((AllMoments.const 2).mul h.norm).mono
    (fun j => (hF.comp_aemeasurable (h.meas j).aemeasurable).aestronglyMeasurable) ?_
  exact fun j => ae_of_all _ fun w => (hb _).trans (le_abs_self _)

theorem tail_moments (t : ℝ) : AllMoments prob (fun _ : Unit => tail t) :=
  AllMoments.fixed fun _ hk => memLp_solution_matrix _ _ _ hk

theorem traceLog_moments (t : ℝ) :
    AllMoments prob (fun _ : Unit => fun ω => traceLog (tail t ω)) :=
  obs_moments (tail_moments t) measurable_traceLog traceLog_le

theorem rotation_moments (t : ℝ) :
    AllMoments prob (fun _ : Unit => fun ω => rotation (tail t ω)) :=
  obs_moments (tail_moments t) measurable_rotation rotation_le

theorem colLog_moments (t : ℝ) :
    AllMoments prob (fun _ : Unit => fun ω => colLog (tail t ω)) :=
  obs_moments (tail_moments t) measurable_colLog colLog_le

theorem diff_moments (t : ℝ) :
    AllMoments prob (fun _ : Unit => fun ω => diff (tail t ω)) :=
  (traceLog_moments t).sub (colLog_moments t)

theorem tail_eq (r : ℝ) (hr : 0 ≤ r) : tail (r^2) = flow r 1 := by
  unfold tail
  rw [flow_eq _ _ (sq_nonneg _),sqrt_sq hr,one_mul,flow_eq _ _ zero_le_one,sqrt_one,mul_one]

theorem flow_one (r : ℝ) : flow r 1 = G (TraceNodes.target r) 0 := by
  rw [flow_eq _ _ zero_le_one,sqrt_one,mul_one]

theorem times_law {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IdentDistrib (tail (s+t)) (fun w : Ω × Ω => tail s w.1 * tail t w.2) prob joint :=
  (flow_law 1 hs ht).comp measurable_fst

theorem weighted_integral {F : Mat → ℝ} (hm : Measurable F)
    (hi : ∀ t, AllMoments prob (fun _ : Unit => fun ω => F (tail t ω)))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {W : Ω → ℝ} (hw : MemLp W 2 prob) :
    Integrable (fun w : Ω × Ω => W w.1 * F (tail s w.1 * tail t w.2)) joint ∧
    (∫ w : Ω × Ω, W w.1 * F (tail s w.1 * tail t w.2) ∂joint) =
      ∫ ω, W ω * expectation F (tail s ω) t ∂prob := by
  have h : MemLp (fun ω => F (tail (s+t) ω)) 2 prob := by
    have he := (hi (s+t)).mem () 1 le_rfl
    norm_num at he
    exact he
  have hf : MemLp (fun w : Ω × Ω => F (tail s w.1 * tail t w.2)) 2 joint :=
    ((times_law hs ht).comp hm).memLp_snd h
  have h' : Integrable (fun w : Ω × Ω => W w.1 * F (tail s w.1 * tail t w.2)) joint :=
    (hw.comp_measurePreserving measurePreserving_fst).integrable_mul hf
  refine ⟨h',?_⟩
  rw [integral_prod _ h']
  simp_rw [integral_const_mul,expectation]

theorem joint_cauchy {f g : Ω × Ω → ℝ} (hf : MemLp f 2 joint) (hg : MemLp g 2 joint) :
    |∫ w, f w * g w ∂joint| ≤ lpNorm f 2 joint * lpNorm g 2 joint := by
  let _ := TraceLp.two
  have h : lpNorm (f*g) 1 joint ≤ lpNorm f 2 joint * lpNorm g 2 joint := by
    rw [← toReal_eLpNorm,← toReal_eLpNorm,← toReal_eLpNorm,← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top)
      (eLpNorm_smul_le_mul_eLpNorm hf.aestronglyMeasurable hg.aestronglyMeasurable)
  rw [lpNorm_one_eq_integral_norm (hf.mul hg (r := 1)).aestronglyMeasurable] at h
  exact (norm_integral_le_integral_norm (fun w => f w * g w)).trans h

theorem lpNorm_two_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : lpNorm f 2 μ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness) hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs,← one_div,← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem lpNorm_four_pow {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 4 μ) : lpNorm f 4 μ ^ 4 = ∫ x, f x ^ 4 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness) hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat, ← Real.rpow_mul_natCast (integral_nonneg fun _ => by positivity)]
  norm_num [Real.norm_eq_abs,Even.pow_abs (by decide : Even 4)]

end Hubbard.TraceRank
