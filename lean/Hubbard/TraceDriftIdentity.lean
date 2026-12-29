module

public import Hubbard.TraceGaugeLimit
public import Hubbard.TraceMarkedDeriv
public import Hubbard.TraceTiltDeriv
public import Hubbard.TraceLateMark
public import Hubbard.TraceColumn
public import Hubbard.TraceScaleMoment

/-! # Drift identity and the Hermite component of the response -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
namespace Hubbard.TraceRank
open TraceBrownian TraceSystem TraceBudget TraceReplica Sphere

def markedLog (r : ℝ) := ∫ ω, hermite ω * traceLog (flow r 1 ω) ∂prob
def markedTurn (r : ℝ) := ∫ ω, markTime (r^2) ω * rotation (tail (r^2) ω) ∂prob

theorem drift_identity {r : ℝ} (hr : 0 < r) :
    signal r = 2 * markedLog r - 2 * markedTurn r := by
  have h : HasDerivAt (fun ξ => ∫ ω, m ω * traceLog (G (TraceNodes.target r) ξ ω) ∂prob)
      (r * signal r) 0 := marked_deriv r hr
  rw [funext (gauge_integral r)] at h
  have hx := h.unique (tilted_deriv r)
  have ht : markedTurn r = r * ∫ ω, m ω * rotation (G (TraceNodes.target r) 0 ω) ∂prob := by
    rw [markedTurn,tail_eq r hr.le,flow_one,← integral_const_mul]
    simp only [markTime,Real.sqrt_sq hr.le,mul_assoc]
  apply mul_left_cancel₀ hr.ne'
  rw [ht,markedLog,flow_one,hx]
  unfold hermite
  ring

theorem markedLog_limit : Tendsto markedLog atTop (𝓝 (1/3)) := by
  have hh := markedDiff_limit.add marked_column_limit
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  have h₁ : MemLp (fun ω => diff (flow r 1 ω)) 2 prob := by
    rw [← tail_eq r hr]
    have hi := (diff_moments (r^2)).mem () 1 le_rfl
    norm_num at hi
    exact hi
  have h₂ : MemLp (fun ω => colLog (flow r 1 ω)) 2 prob := by
    rw [← tail_eq r hr]
    have hi := (colLog_moments (r^2)).mem () 1 le_rfl
    norm_num at hi
    exact hi
  have hi : Integrable (fun ω => hermite ω * diff (flow r 1 ω)) prob :=
    memLp_hermite.integrable_mul h₁
  have hj : Integrable (fun ω => hermite ω * colLog (flow r 1 ω)) prob :=
    memLp_hermite.integrable_mul h₂
  rw [markedDiff,markedLog,← integral_add hi hj]
  simp only [diff,mul_sub,sub_add_cancel]

end Hubbard.TraceRank
