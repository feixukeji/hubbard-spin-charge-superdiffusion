module

public import Hubbard.Current
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating generator approximations along the current flow

The generator is specified by its graph at time zero. The group law
transports this derivative to every real time. We only need continuity
of the given current orbit.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace Hubbard

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {j : ℝ → V}

/-- An isometric time evolution with the prescribed current trajectory. -/
structure CurrentFlow (j : ℝ → V) where
  U : ℝ → V →ₗᵢ[ℝ] V
  zero : ∀ v, U 0 v = v
  add : ∀ s t v, U (s+t) v = U s (U t v)
  current : ∀ t, j t = U t (j 0)
  continuous : Continuous j

namespace CurrentFlow

variable (F : CurrentFlow j)

/-- The unbounded generator is used only on its domain. -/
def Generates (P D : V) : Prop := HasDerivAt (fun t => F.U t P) D 0

include F in
theorem orbit : Orbit j := by
  refine ⟨F.continuous, fun s => ⟨F.U s, fun t => ?_⟩⟩
  rw [F.current (s+t), F.add, ← F.current]

theorem generates_zero : F.Generates 0 0 := by
  simpa only [Generates, map_zero] using hasDerivAt_const (0:ℝ) (0:V)

variable {F} {P D : V}

theorem Generates.sub {P' D' : V} (hp : F.Generates P D) (hp' : F.Generates P' D') :
    F.Generates (P-P') (D-D') := by
  unfold Generates at *
  simpa only [map_sub] using! hp.sub hp'

theorem Generates.sum {ι : Type*} (s : Finset ι) {A B : ι → V}
    (h : ∀ i ∈ s, F.Generates (A i) (B i)) :
    F.Generates (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  unfold Generates at *
  simp only [map_sum]
  exact HasDerivAt.fun_sum h

theorem Generates.at_time (h : F.Generates P D) (t : ℝ) :
    HasDerivAt (fun s => F.U s P) (F.U t D) t := by
  have h' : HasDerivAt (fun s => F.U s P) D (t - t) := by
    rw [sub_self]; exact h
  have g := (F.U t).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (h'.comp_sub_const t t)
  simpa only [Function.comp_def, LinearIsometry.coe_toContinuousLinearMap,
    ← F.add, add_sub_cancel] using g

variable [CompleteSpace V]

theorem Generates.intervalIntegrable (h : F.Generates P D) (a b : ℝ) :
    IntervalIntegrable (fun t => F.U t D) volume a b := by
  have he : (fun t => F.U t D) = deriv (fun t => F.U t P) :=
    funext fun t => (h.at_time t).deriv.symm
  rw [intervalIntegrable_iff]
  refine (intervalIntegrable_iff.mp (intervalIntegrable_const (c := ‖D‖))).mono' ?_ (Eventually.of_forall fun t => (F.U t).norm_map D |>.le)
  rw [he]
  exact aestronglyMeasurable_deriv _ _

theorem Generates.integral_eq (h : F.Generates P D) (t : ℝ) :
    (∫ s in (0:ℝ)..t, F.U s D) = F.U t P - P := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => h.at_time s) (h.intervalIntegrable _ _), F.zero]

/-- The defect is the actual time integral of the generator error. -/
theorem Generates.expansion (h : F.Generates P D) (t : ℝ) :
    integrated j t = F.U t P - P + ∫ s in (0:ℝ)..t, F.U s (j 0 - D) := by
  simp_rw [map_sub, ← F.current]
  rw [intervalIntegral.integral_sub (F.continuous.intervalIntegrable 0 t)
    (h.intervalIntegrable _ _), h.integral_eq, integrated, add_sub_cancel]

omit [CompleteSpace V] in
theorem defect_bound (F : CurrentFlow j) (D : V) {t : ℝ} (ht : 0 ≤ t) :
    ‖∫ s in (0:ℝ)..t, F.U s (j 0 - D)‖ ≤ ‖j 0 - D‖ * t := by
  simpa only [sub_zero, abs_of_nonneg ht] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => F.U s (j 0 - D)) (fun s _ => ((F.U s).norm_map _).le)

end CurrentFlow
end Hubbard
