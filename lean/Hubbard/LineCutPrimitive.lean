module

public import Hubbard.LineCutEnergy
public import Hubbard.LineRotationLocal
public import Hubbard.LineMomentumNorm
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration by parts at the spin end of a displaced current-spin pair

The differentiated observable is an operator product on the actual algebra.
The order of its factors is fixed throughout the calculation. The endpoint
and remainder both use the same integrated current.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
namespace Hubbard.Line
open CARTrace

def cutPair (pos : Bool) (R : ℕ) (a b : Axis) :=
  bandProduct (cutBand pos R) (cutWeight pos R) (currentAxis a 0) (spinAxis b 0)

def cutSpinEnd (diff : Bool) (b : Axis) :=
  if diff then currentAxis b 0 else spinAxis b 0

def cutTerm (p : Model) (diff pos : Bool) (R : ℕ) (a b : Axis) (t : ℝ) :=
  bandProduct (cutBand pos R) (bandWeight diff pos R)
    (∫ s in (0:ℝ)..t, flow p s (currentAxis a 0)) (flow p t (cutSpinEnd diff b))

variable (p : Model) (pos : Bool) {R : ℕ} (a b : Axis)

theorem cutPair_eq_sum (R : ℕ) :
    cutPair pos R a b = ∑ r ∈ cutBand pos R, cutWeight pos R r •
      (currentAxis a 0 * spinAxis b r) := by
  simp only [cutPair, bandProduct, translate_spinAxis, zero_add]

theorem cutPair_mem (R : ℕ) :
    cutPair pos R a b ∈ alg annihilate (around 0 (2*R+1)) := by
  rw [cutPair_eq_sum]
  refine sum_mem fun r hr => (alg annihilate _).smul_mem (mul_mem ?_ ?_) _
  · exact alg_mono (Set.Icc_subset_Icc (by omega) (by omega)) (evenAlg_le (currentAxis_even a 0))
  · have hr' := (cutBand_diameter pos hr).2
    exact alg_mono (Set.Icc_subset_Icc (by omega) (by omega)) (evenAlg_le (spinAxis_even b r))

theorem cutTerm_false (R : ℕ) (t : ℝ) :
    cutTerm p false pos R a b t =
      ∑ r ∈ cutBand pos R, cutWeight pos R r •
        ((∫ s in (0:ℝ)..t, flow p s (currentAxis a 0)) * flow p t (spinAxis b r)) := by
  simp only [cutTerm, bandWeight, cutSpinEnd, Bool.false_eq_true, ↓reduceIte,
    bandProduct, translate_flow, translate_spinAxis, zero_add]

theorem cutTerm_true (hr : 0 < R) (t : ℝ) :
    cutTerm p true pos R a b t =
      ∑ r ∈ cutBand pos R, cutWeight pos R r •
        ((∫ s in (0:ℝ)..t, flow p s (currentAxis a 0)) *
          flow p t (currentAxis b (r-1) - currentAxis b r)) := by
  simp only [cutTerm, bandWeight, cutSpinEnd, ↓reduceIte, bandProduct,
    translate_flow, translate_currentAxis, zero_add, map_sub, mul_sub]
  exact (cutWeight_summation_by_parts pos hr
    (fun r => (∫ s in (0:ℝ)..t, flow p s (currentAxis a 0)) * flow p t (currentAxis b r))).symm

theorem cutTerm_derivative (hf : p.h = 0) (hr : 0 < R) (t : ℝ) :
    HasDerivAt (cutTerm p false pos R a b)
      (flow p t (cutPair pos R a b) + cutTerm p true pos R a b t) t := by
  have hc := continuous_flow p (currentAxis a 0)
  have hi : HasDerivAt (fun u => ∫ s in (0:ℝ)..u, flow p s (currentAxis a 0))
      (flow p t (currentAxis a 0)) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rw [funext (cutTerm_false p pos a b R), cutPair_eq_sum, cutTerm_true p pos a b hr]
  simp only [map_sum, map_smul, map_mul, ← Finset.sum_add_distrib, ← smul_add]
  exact HasDerivAt.fun_sum fun r _ =>
    (hi.mul (hasDerivAt_spinAxis p hf b r t)).const_smul (cutWeight pos R r)

theorem cutTerm_zero (R : ℕ) : cutTerm p false pos R a b 0 = 0 := by
  simp [cutTerm_false]

theorem continuous_cutTerm_true (hr : 0 < R) : Continuous (cutTerm p true pos R a b) := by
  rw [funext (cutTerm_true p pos a b hr)]
  have hi : Continuous (fun u => ∫ s in (0:ℝ)..u, flow p s (currentAxis a 0)) :=
    intervalIntegral.continuous_primitive (fun _ _ =>
      (continuous_flow p (currentAxis a 0)).intervalIntegrable _ _) 0
  refine continuous_finsetSum _ fun r _ => ?_
  exact (hi.mul (continuous_flow p (currentAxis b (r-1) - currentAxis b r))).const_smul
    (cutWeight pos R r)

theorem integrated_cutPair (hf : p.h = 0) (hr : 0 < R) (t : ℝ) :
    (∫ s in (0:ℝ)..t, flow p s (cutPair pos R a b)) =
      cutTerm p false pos R a b t - (∫ s in (0:ℝ)..t, cutTerm p true pos R a b s) := by
  have h₁ := continuous_flow p (cutPair pos R a b)
  have h₂ := continuous_cutTerm_true p pos a b hr
  rw [eq_sub_iff_add_eq, ← intervalIntegral.integral_add (h₁.intervalIntegrable _ _)
    (h₂.intervalIntegrable _ _), intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => cutTerm_derivative p pos a b hf hr s)
    ((h₁.add h₂).intervalIntegrable _ _), cutTerm_zero, sub_zero]

def cutPairVector (R : ℕ) : LineHilbert p :=
  vector p 0 (alg_mem_span p (cutPair_mem pos a b R))

theorem cutPairVector_norm (R : ℕ) (T : ℝ) :
    ‖integrated (fun s => modeFlow p 0 s (cutPairVector p pos a b R)) T‖ =
      momentumNorm p 0 (∫ s in (0:ℝ)..T, flow p s (cutPair pos R a b)) :=
  (momentumNorm_integrated p 0 (cutPair_mem pos a b R) T).symm

theorem cutPair_cross (R : ℕ) :
    cutPairVector p pos .x .y R - cutPairVector p pos .y .x R =
      ∑ r ∈ cutBand pos R, cutWeight pos R r • vector p 0 (JSOp_mem p 0 r) := by
  have hv (r : ℤ) := (lineSpan p).smul_mem (cutWeight pos R r) (JSOp_mem p 0 r)
  rw [cutPairVector, cutPairVector, ← vector_sub]
  have he : cutPair pos R .x .y - cutPair pos R .y .x =
      ∑ r ∈ cutBand pos R, cutWeight pos R r • JSOp 0 r := by
    simp only [cutPair_eq_sum, JSOp_eq_axis, smul_sub, Finset.sum_sub_distrib]
  refine (vector_congr p 0 _ _ he).trans ((vector_sum p 0 (cutBand pos R) hv).trans ?_)
  exact Finset.sum_congr rfl fun r _ => vector_smul p 0 (JSOp_mem p 0 r) _

/-- The operator-valued band identity is exactly the generator already
obtained from the Hubbard Hamiltonian in the momentum completion. -/
theorem cutDY_eq_pairs (hr : 0 < R) :
    cutDY p R = (cutPairVector p true .x .y R - cutPairVector p true .y .x R) +
      (cutPairVector p false .x .y R - cutPairVector p false .y .x R) := by
  rw [cutPair_cross, cutPair_cross, sum_cutWeight true hr, sum_cutWeight false hr]
  simp only [cutDY, yangianTail, yangianB, Nat.cast_add, Nat.cast_one, Bool.false_eq_true,
    ↓reduceIte, smul_add, Finset.sum_add_distrib]

end Hubbard.Line
