module

public import Hubbard.TraceRankLog
public import Hubbard.TraceTurnBound
public import Hubbard.TraceTranspose

/-! # Integrating the rank-one comparison on a terminal block -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceRank
open Sphere TraceBrownian TraceSystem Real

def tail (b : ℝ) := flow 1 b
def pr (g : Mat) (v : Direction) (b : ℝ) (ω : Ω) := proj (angle g (tail b ω)) v
def err (g : Mat) (v : Direction) (b : ℝ) (ω : Ω) := defect g (tail b ω) * (pr g v b ω)⁻¹
def density (g : Mat) (v : Direction) (b : ℝ) (ω : Ω) :=
  (pr g v b ω ^ 2)^(-(3/4:ℝ))
def logPr (g : Mat) (v : Direction) (b : ℝ) (ω : Ω) := log (pr g v b ω)
def expectation (F : Mat → ℝ) (g : Mat) (b : ℝ) := ∫ ω, F (g * tail b ω) ∂prob

@[fun_prop] theorem tail_measurable (b : ℝ) : Measurable (tail b) :=
  TraceReplica.measurable_atTime .. 

@[fun_prop] theorem measurable_first : Measurable first := by
  exact measurable_pi_iff.mpr fun i => by simp_rw [first_apply]; fun_prop

@[fun_prop] theorem measurable_sizeSq : Measurable sizeSq :=
  measurable_sqLen.comp measurable_first

@[fun_prop] theorem measurable_factor : Measurable factor := by
  unfold factor
  fun_prop

@[fun_prop] theorem measurable_testRow : Measurable testRow := by
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i <;> simp [testRow]
  fun_prop

@[fun_prop] theorem measurable_axis : Measurable axis :=
  measurable_bloch.comp (measurable_testRow.comp measurable_factor)

@[fun_prop] theorem measurable_traceLog : Measurable traceLog := by
  unfold traceLog TraceLog.H TraceLog.argument Matrix.trace
  simp only [Matrix.diag_apply]
  fun_prop

@[fun_prop] theorem measurable_colLog : Measurable colLog := by
  unfold colLog colLen
  fun_prop

@[fun_prop] theorem measurable_diff : Measurable diff :=
  measurable_traceLog.sub measurable_colLog

@[fun_prop] theorem measurable_rotation : Measurable rotation := by
  refine measurable_vel.comp (show Measurable (fun g : Mat => (g.trace, tangent g)) from ?_)
  simp only [tangent_eq,Matrix.trace,Matrix.diag_apply]
  fun_prop

@[fun_prop] theorem measurable_pr (g : Mat) (v : Direction) (b : ℝ) : Measurable (pr g v b) := by
  change Measurable (fun ω => √(1-U (first g) v b ω))
  fun_prop

@[fun_prop] theorem measurable_logPr (g : Mat) (v : Direction) (b : ℝ) :
    Measurable (logPr g v b) := (measurable_pr ..).log

@[fun_prop] theorem measurable_magnitude (g : Mat) : Measurable (magnitude g) := by
  have h : Measurable (output g) := by
    apply measurable_pi_iff.mpr
    intro j
    simp only [output_apply,Matrix.mul_apply]
    fun_prop
  exact ((measurable_sqLen.comp h).mul_const _).sqrt

theorem measurable_traceErr (g : Mat) (b : ℝ) : Measurable (fun ω => traceErr g (tail b ω)) :=
  (measurable_traceLog.comp (measurable_const.mul (tail_measurable b))).sub
    (((measurable_magnitude g).comp (tail_measurable b)).log.add (measurable_logPr g _ b))

theorem measurable_colErr (g : Mat) (b : ℝ) : Measurable (fun ω => colErr g (tail b ω)) :=
  (measurable_colLog.comp (measurable_const.mul (tail_measurable b))).sub
    (((measurable_magnitude g).comp (tail_measurable b)).log.add (measurable_logPr g _ b))

theorem ae_tail_det {b : ℝ} (hb : 1 ≤ b) : ∀ᵐ ω ∂prob, (tail b ω).det = 1 :=
  ae_det_flow 1 (zero_le_one.trans hb)

variable {g : Mat} {b : ℝ} {v : Direction}

theorem logPr_eq (hg : g.det = 1) (hv : unit v) (hb : 1 ≤ b) :
    logPr g v b =ᵐ[prob] fun ω => angleLog (first g) v b ω / 2 :=
  (ae_tail_det hb).mono fun _ hh => angle_log_eq hg hh hv

theorem logPr_estimate (hg : g.det = 1) (hv : unit v) (hb : 1 ≤ b) :
    Integrable (logPr g v b) prob ∧
    |(∫ ω, logPr g v b ω ∂prob) + 1/2| ≤ 4 * exp 1 * exp (-b) ∧
    Integrable (fun ω => logPr g v b ω ^ 4) prob ∧
    (∫ ω, logPr g v b ω ^ 4 ∂prob) ≤ angleLogCost ^ 4 := by
  have h := (sphere_moments (first_ne hg) hv hb).1
  have hu := (ae_unit_direction (first_ne hg) (zero_le_one.trans hb)).mono
    (fun _ hn => gap_range hn hv)
  have hh := angle_log_mean hb (measurable_U ..) hu h
  obtain ⟨hm,hL⟩ := angle_log_lp hb (measurable_U ..) hu h
  have he := logPr_eq hg hv hb
  have hi : MemLp (logPr g v b) 4 prob := by
    rw [memLp_congr_ae he]
    simp only [div_eq_mul_inv]
    exact (hm.mono_exponent (by norm_num : (4:ℝ≥0∞) ≤ 8)).mul_const _
  have hnorm : lpNorm (logPr g v b) 4 prob ≤ angleLogCost := by
    refine (TraceLp.mono hi.aestronglyMeasurable
      (hm.mono_exponent (by norm_num : (4:ℝ≥0∞) ≤ 8)).norm ?_).trans ?_
    · filter_upwards [he] with ω hw
      rw [hw,norm_div,Real.norm_ofNat]
      exact div_le_self (norm_nonneg _) (by norm_num)
    · rw [lpNorm_norm hm.aestronglyMeasurable]
      exact (TraceLp.lower hm (by norm_num)).trans hL
  have hm' : MemLp (logPr g v b) (1 * (↑(4:ℕ):ℝ≥0∞)) prob := by simpa using hi
  obtain ⟨hp,hLp⟩ := Contract.lpNorm_abs_pow (d := 4) (by decide) hm'
  simp only [Even.pow_abs (by decide : Even 4),one_mul,Nat.cast_ofNat] at hp hLp
  refine ⟨hi.integrable (by norm_num),?_,hp.integrable le_rfl,?_⟩
  · rw [integral_congr_ae he,integral_div,← add_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    unfold angleLog
    linarith
  · rw [lpNorm_one_eq_integral_norm hp.aestronglyMeasurable] at hLp
    simp only [Real.norm_eq_abs,abs_pow,Even.pow_abs (by decide : Even 4)] at hLp
    exact hLp.le.trans (pow_le_pow_left₀ lpNorm_nonneg hnorm _)

theorem fourth_sum (x y : ℝ) : (x+y)^4 ≤ 8*(x^4+y^4) := by
  have h : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) h 2,sq_nonneg (x^2-y^2)]

theorem fourth_four (x y z w : ℝ) :
    (x-y+(z-w))^4 ≤ 64*(x^4+y^4+(z^4+w^4)) := by
  rw [sub_eq_add_neg x,sub_eq_add_neg z]
  linarith [fourth_sum (x + -y) (z + -w),fourth_sum x (-y),fourth_sum z (-w)]

end Hubbard.TraceRank
