module

public import Hubbard.SphereProcess
public import Hubbard.SphereProjection
public import Hubbard.SphereAngleIntegral

/-! # Angular mixing for arbitrary initial and terminal directions -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix ENNReal
namespace Hubbard.Sphere
open TraceBrownian TraceSystem

def gapNoise (n v : Direction) := (-1/2:ℝ) • projectedNoise n v

theorem gap_variance {n v : Direction} (hn : unit n) (hv : unit v) :
    inner3 (gapNoise n v) (gapNoise n v) = 2*gap n v*(1-gap n v) := by
  rw [gapNoise,inner3_smul_left,inner3_smul_right,projectedNoise_pair hn,inner3_self hv,gap]
  ring

theorem tangent_covariance {n : Direction} (hn : unit n) (v : Direction) :
    inner3 (projectedNoise n (transverse v)) (gapNoise n v) =
      (1-2*gap n v)*inner3 n (transverse v) := by
  rw [gapNoise,inner3_smul_right,projectedNoise_pair hn,transverse_orthogonal,gap]
  ring

def direction (u : Row) (t : ℝ) (ω : Ω) := bloch (u ᵥ* flow 1 t ω)
def U (u : Row) (v : Direction) (t : ℝ) (ω : Ω) := gap (direction u t ω) v
def tangentValue (u : Row) (v : Direction) (t : ℝ) (ω : Ω) :=
  inner3 (direction u t ω) (transverse v)

@[fun_prop] theorem measurable_direction (u : Row) (t : ℝ) : Measurable (direction u t) := by
  apply measurable_bloch.comp
  apply measurable_pi_iff.mpr
  intro i
  simp only [Matrix.vecMul,dotProduct,flow,TraceReplica.atTime]
  fun_prop

@[fun_prop] theorem measurable_U (u : Row) (v : Direction) (t : ℝ) : Measurable (U u v t) := by
  unfold U gap inner3
  fun_prop

@[fun_prop] theorem measurable_tangentValue (u : Row) (v : Direction) (t : ℝ) :
    Measurable (tangentValue u v t) := by
  unfold tangentValue inner3
  fun_prop

variable {u : Row} {v : Direction} {t : ℝ}

theorem ae_unit_direction (hu : u ≠ 0) (ht : 0 ≤ t) :
    ∀ᵐ ω ∂prob, unit (direction u t ω) :=
  ae_unit_dir () u (fun _ => 1) hu ht

theorem sphere_moments (hu : u ≠ 0) (hv : unit v) (ht : 1 ≤ t) :
    ProjectionMoments prob t (U u v t) ∧
    TangentMoments prob t (U u v t) (tangentValue u v t) := by
  let r := fun _ : Unit => (1:ℝ)
  let n := dir () u
  let P : Field Unit := fun x => gap (n x) v
  let Q : Field Unit := fun x => inner3 (n x) (transverse v)
  have h (y : Direction) : Evolves r (fun x => inner3 (n x) y)
      (fun x => projectedNoise (n x) y) (fun x => -2 * inner3 (n x) y) := by
    simpa only [r,one_pow,one_smul,mul_one] using evolves_projected r () hu y
  have hp : Evolves r P (fun x => gapNoise (n x) v) (fun x => 1 - 2 * P x) := by
    have h' := ((Evolves.const 1).sub (h v)).const_mul (1/2)
    have he (x : State Unit) : (1/2)*(1-inner3 (n x) v) = P x := by unfold P gap; ring
    simp_rw [he] at h'
    refine h'.replace (fun s _ => ae_of_all _ fun ω => ?_) (fun s _ => ae_of_all _ fun ω => ?_)
    · rw [zero_sub,smul_neg,gapNoise,neg_div,neg_smul]
    · unfold P gap; ring
  have hr (s : ℝ) (hs : 0 ≤ s) : ∀ᵐ ω ∂prob, unit (n (state r s ω)) :=
    ae_unit_direction hu hs
  constructor
  · refine projection_moments hp (fun s hs => ?_) t ht
    filter_upwards [hr s hs] with ω hn
    exact ⟨(gap_range hn hv).1,(gap_range hn hv).2,gap_variance hn hv⟩
  · refine tangent_moments hp (T := Q) (h _) (fun s hs => ?_) t ht
    filter_upwards [hr s hs] with ω hn
    exact ⟨(gap_range hn hv).1,(gap_range hn hv).2,gap_variance hn hv,tangent_covariance hn v,
      inner3_bound hn (transverse_norm hv)⟩

def angleLog (u : Row) (v : Direction) (t : ℝ) (ω : Ω) := Real.log (1-U u v t ω)
def angleRatio (u : Row) (v : Direction) (t : ℝ) (ω : Ω) :=
  tangentValue u v t ω / (1-U u v t ω)

/-- The projection of the image of every fixed nonzero row has logarithmic
moments and a transverse derivative with integrable singularity. -/
theorem angular_mixing :
    ∃ C > (0:ℝ), ∀ u : Row, u ≠ 0 → ∀ v : Direction, unit v → ∀ t : ℝ, 1 ≤ t →
      (∀ᵐ ω ∂prob, U u v t ω < 1) ∧
      MemLp (fun ω => (1-U u v t ω)^(-(3/4:ℝ))) 1 prob ∧
      (∫ ω, (1-U u v t ω)^(-(3/4:ℝ)) ∂prob) ≤ C ∧
      MemLp (angleLog u v t) 8 prob ∧ lpNorm (angleLog u v t) 8 prob ≤ C ∧
      |(∫ ω, angleLog u v t ω ∂prob) + 1| ≤ C * Real.exp (-t) ∧
      MemLp (angleRatio u v t) (ENNReal.ofReal (3/2)) prob ∧
      lpNorm (angleRatio u v t) (ENNReal.ofReal (3/2)) prob ≤ C ∧
      |∫ ω, angleRatio u v t ω ∂prob| ≤ C * Real.exp (-t) := by
  obtain ⟨C,hC,h⟩ := angle_integral_bounds.{0}
  refine ⟨C,hC,?_⟩
  intro u hu v hv t ht
  obtain ⟨hp,hq⟩ := sphere_moments hu hv ht
  have hn := ae_unit_direction hu (zero_le_one.trans ht)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h prob t ht (U u v t) (measurable_U ..)
    (hn.mono fun _ hw => gap_range hw hv) hp
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇ _ (measurable_tangentValue ..)
    (hn.mono fun _ hw => transverse_bound hw hv) hq⟩

end Hubbard.Sphere
