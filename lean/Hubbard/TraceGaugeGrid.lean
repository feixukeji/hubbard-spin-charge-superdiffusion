module

public import Hubbard.TraceTranslation
public import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Deterministic rotations of the Brownian grid

The characteristic function of a triple depends only on the sum of
squares of the three frequencies. Each time slice can therefore be
rotated separately while leaving its third coordinate unchanged.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset WithLp
open scoped NNReal
namespace Hubbard.TraceSystem.Gauge
open TraceBrownian

def turn (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1, x 2]

@[simp] theorem turn_last (t : ℝ) (x : Fin 3 → ℝ) : turn t x 2 = x 2 := rfl

@[fun_prop] theorem measurable_turn (t : ℝ) : Measurable (turn t) := by
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i <;> simp [turn] <;> fun_prop

private theorem turn_sq (t : ℝ) (x : Fin 3 → ℝ) :
    (∑ i, turn t x i ^ 2) = ∑ i, x i ^ 2 := by
  simp [Fin.sum_univ_three,turn]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq t

private theorem turn_inner (t : ℝ) (x : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (toLp 2 (turn t x)) v = inner ℝ (toLp 2 x) (toLp 2 (turn (-t) v.ofLp)) := by
  simp [PiLp.inner_apply,Fin.sum_univ_three,turn]
  ring

private theorem char_product (s : ℝ≥0) (x : Fin 3 → ℝ) :
    (∏ i, charFun (gaussianReal 0 s) (x i)) =
      Complex.exp (-((s:ℝ):ℂ) * ((∑ i, x i ^ 2 : ℝ) : ℂ) / 2) := by
  simp only [charFun_gaussianReal,Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,
    ← Complex.exp_sum,Complex.ofReal_sum,Complex.ofReal_pow]
  rw [Finset.mul_sum,Finset.sum_div]
  exact congrArg Complex.exp (sum_congr rfl fun _ _ => by ring)

theorem map_turn (N : ℕ) (t : ℝ) : (noiseLaw N).map (turn t) = noiseLaw N := by
  let μ := fun _ : Fin 3 => gaussianReal 0 (1 / (N:ℝ≥0))
  refine (charFun_eq_pi_iff (E := fun _ : Fin 3 => ℝ) (μ := μ)).mp ?_
  intro v
  let w : EuclideanSpace ℝ (Fin 3) := toLp 2 (turn (-t) v.ofLp)
  have he : charFun (((noiseLaw N).map (turn t)).map (toLp 2)) v =
      charFun ((noiseLaw N).map (toLp 2)) w := by
    rw [charFun_apply,charFun_apply,← MeasurableEquiv.coe_toLp,integral_map_equiv,
      integral_map_equiv,integral_map (measurable_turn t).aemeasurable]
    · simp only [MeasurableEquiv.coe_toLp,turn_inner,w]
    · exact Measurable.aestronglyMeasurable (by fun_prop)
  rw [he,noiseLaw,charFun_pi]
  simp only [μ,char_product,w,turn_sq]

def turnGrid (N : ℕ) (s : Fin N → ℝ) (x : Fin N → Fin 3 → ℝ) (i : Fin N) :=
  turn (s i) (x i)

theorem endpoint_turnGrid (N : ℕ) (s : Fin N → ℝ) (x : Fin N → Fin 3 → ℝ) :
    endpoint N (turnGrid N s x) = endpoint N x := rfl

theorem turnGrid_hasLaw (N : ℕ) (s : Fin N → ℝ) :
    HasLaw (turnGrid N s) (gridLaw N) (gridLaw N) := by
  have hm : Measurable (turnGrid N s) :=
    measurable_pi_iff.mpr fun i => (measurable_turn (s i)).comp (measurable_pi_apply i)
  refine ⟨hm.aemeasurable,?_⟩
  unfold turnGrid gridLaw
  rw [Measure.pi_map_pi (f := fun i => turn (s i)) (fun i => (measurable_turn _).aemeasurable)]
  simp only [map_turn]

end Hubbard.TraceSystem.Gauge
