module

public import Hubbard.TraceRankMoments
public import Hubbard.TraceTranspose

/-!
# Moving the endpoint mark before the terminal rotation block

Transpose symmetry makes the two half-interval contributions equal.
Keeping the mark on the first half allows us to integrate out the
last `b` units of the second half before applying Cauchy–Schwarz.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceRank
open Sphere TraceBrownian TraceSystem TraceReplica

namespace EarlyMark

private theorem mark_mem (t : ℝ) : MemLp (markTime t) 2 prob :=
  (memLp_m (by finiteness)).const_mul (Real.sqrt t)

private theorem tail_mem (t : ℝ) : MemLp (tail t) 2 prob :=
  memLp_solution_matrix_two _ _

private theorem rotation_mem (t : ℝ) :
    MemLp (fun ω => rotation (tail t ω)) 2 prob := by
  simpa using (rotation_moments t).mem () 1 le_rfl

private theorem measurable_average (b : ℝ) :
    Measurable (fun g : Mat => expectation rotation g b) := by
  have h : Measurable (fun w : Mat × Ω => rotation (w.1 * tail b w.2)) :=
    measurable_rotation.comp (measurable_fst.mul ((tail_measurable b).comp measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := prob)).measurable

private theorem rotation_mul_le (g h : Mat) : ‖rotation (g*h)‖ ≤ 2 * ‖g‖ * ‖h‖ := by
  rw [mul_assoc]
  exact (rotation_le _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num))

private theorem rotation_mul_integrable (g : Mat) (t : ℝ) :
    Integrable (fun ω => rotation (g * tail t ω)) prob :=
  (((tail_mem t).integrable (by norm_num)).norm.const_mul (2 * ‖g‖)).mono'
    (measurable_rotation.comp (measurable_const.mul (tail_measurable t))).aestronglyMeasurable
    (ae_of_all _ fun _ => rotation_mul_le _ _)

private theorem average_add (g : Mat) {s b : ℝ} (hs : 0 ≤ s) (hb : 0 ≤ b) :
    expectation rotation g (s+b) =
      ∫ η, expectation rotation (g * tail s η) b ∂prob := by
  have hl := (times_law hs hb).comp
    (show Measurable (fun h : Mat => rotation (g*h)) from
      measurable_rotation.comp (measurable_const.mul measurable_id))
  have hi := hl.integrable_snd (rotation_mul_integrable g (s+b))
  refine hl.integral_eq.trans ((integral_prod _ hi).trans ?_)
  simp only [Function.comp_apply,expectation,mul_assoc]

end EarlyMark

open EarlyMark

/-- Linear growth of the rotation and the first moment of the terminal
matrix suffice to control the conditional average in L². -/
theorem memLp_expectation_rotation_tail (s b : ℝ) :
    MemLp (fun ω => expectation rotation (tail s ω) b) 2 prob := by
  have hi := ((tail_mem b).integrable (by norm_num)).norm
  refine ((tail_mem s).norm.const_mul (2 * ∫ η, ‖tail b η‖ ∂prob)).mono'
    ((measurable_average b).comp (tail_measurable s)).aestronglyMeasurable ?_
  refine ae_of_all _ fun ω => ?_
  unfold expectation
  refine (norm_integral_le_of_norm_le (hi.const_mul (2 * ‖tail s ω‖))
    (ae_of_all _ fun _ => rotation_mul_le _ _)).trans_eq ?_
  rw [integral_const_mul]
  ring

theorem memLp_early_rotation (x b : ℝ) :
    MemLp (fun ω => expectation rotation (tail (2*x-b) ω) b) 2 prob :=
  memLp_expectation_rotation_tail _ _

theorem integrable_markTime_rotation (t : ℝ) :
    Integrable (fun ω => markTime t ω * rotation (tail t ω)) prob :=
  (mark_mem t).integrable_mul (rotation_mem t)

namespace EarlyMark

private theorem half_identity {x : ℝ} (hx : 0 ≤ x) :
    (∫ ω, markTime (2*x) ω * rotation (tail (2*x) ω) ∂prob) =
      2 * ∫ ω, markTime x ω * expectation rotation (tail x ω) x ∂prob := by
  have h := (flow_law 1 hx hx).comp
    (show Measurable (fun p : Mat × ℝ => p.2 * rotation p.1) from
      measurable_snd.mul (measurable_rotation.comp measurable_fst))
  have hf : MemLp (fun w : Ω × Ω => rotation (tail x w.1 * tail x w.2)) 2 joint :=
    ((times_law hx hx).comp measurable_rotation).memLp_snd (rotation_mem _)
  have hr : Integrable (fun w : Ω × Ω =>
      markTime x w.2 * rotation (tail x w.1 * tail x w.2)) joint :=
    ((mark_mem x).comp_measurePreserving measurePreserving_snd).integrable_mul hf
  obtain ⟨hl,he⟩ := weighted_integral measurable_rotation rotation_moments hx hx (mark_mem x)
  have hswap : (∫ w : Ω × Ω, markTime x w.2 * rotation (tail x w.1 * tail x w.2) ∂joint) =
      ∫ w : Ω × Ω, markTime x w.1 * rotation (tail x w.1 * tail x w.2) ∂joint :=
    integral_markTime_swap 1 x hx rotation measurable_rotation rotation_transpose
  rw [two_mul x]
  refine h.integral_eq.trans ?_
  change (∫ w : Ω × Ω, (markTime x w.1 + markTime x w.2) *
    rotation (tail x w.1 * tail x w.2) ∂joint) = _
  simp only [add_mul]
  rw [integral_add hl hr,hswap,he,two_mul]

end EarlyMark

/-- Exact identity after the terminal block has been integrated out.
The mark depends only on the first of the two remaining paths. -/
theorem early_rotation_eq {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hbx : b ≤ x) :
    (∫ ω, markTime (2*x) ω * rotation (tail (2*x) ω) ∂prob) =
      2 * ∫ w : Ω × Ω, markTime x w.1 *
        expectation rotation (tail x w.1 * tail (x-b) w.2) b ∂joint := by
  have hs := sub_nonneg.mpr hbx
  have hz := ((times_law hx hs).comp (measurable_average b)).memLp_snd
    (memLp_expectation_rotation_tail _ b)
  have hi : Integrable (fun w : Ω × Ω => markTime x w.1 *
      expectation rotation (tail x w.1 * tail (x-b) w.2) b) joint :=
    ((mark_mem x).comp_measurePreserving measurePreserving_fst).integrable_mul hz
  rw [half_identity hx,integral_prod _ hi]
  refine congrArg (2 * ·) (integral_congr_ae (ae_of_all _ fun ω => ?_))
  have he := average_add (tail x ω) hs hb
  rw [sub_add_cancel] at he
  dsimp only
  rw [integral_const_mul,he]

theorem early_rotation {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) (hbx : b ≤ x) :
    |∫ ω, markTime (2*x) ω * rotation (tail (2*x) ω) ∂prob| ≤
      2 * lpNorm (markTime x) 2 prob *
        lpNorm (fun ω => expectation rotation (tail (2*x-b) ω) b) 2 prob := by
  let W := markTime x
  let Z := fun ω => expectation rotation (tail (2*x-b) ω) b
  let Y := fun w : Ω × Ω => expectation rotation (tail x w.1 * tail (x-b) w.2) b
  have hl : IdentDistrib Z Y prob joint := by
    have h := (times_law hx (sub_nonneg.mpr hbx)).comp (measurable_average b)
    rw [show x + (x-b) = 2*x-b by ring] at h
    exact h
  have hw : MemLp (W ∘ Prod.fst) 2 joint :=
    (mark_mem x).comp_measurePreserving measurePreserving_fst
  have hy : MemLp Y 2 joint := hl.memLp_snd (memLp_early_rotation x b)
  have hw' : lpNorm (W ∘ Prod.fst) 2 joint = lpNorm W 2 prob :=
    congrArg ENNReal.toReal
      (eLpNorm_comp_measurePreserving (p := 2) (mark_mem x).aestronglyMeasurable
        (measurePreserving_fst (ν := prob)))
  have hy' : lpNorm Y 2 joint = lpNorm Z 2 prob :=
    congrArg ENNReal.toReal (hl.eLpNorm_eq 2).symm
  have h := joint_cauchy hw hy
  rw [hw',hy'] at h
  rw [early_rotation_eq hx hb hbx,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

end Hubbard.TraceRank
