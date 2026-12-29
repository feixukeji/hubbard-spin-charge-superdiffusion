module

public import Hubbard.SphereInverseBounds
public import Hubbard.SphereRowStep
public import Hubbard.TraceMultiLaw
public import Hubbard.TraceDet
public import Hubbard.TraceUniform

/-!
# Uniform moments of rows, inverse squared lengths and logarithms

For a fixed nonzero row the inverse squared length is bounded by a
constant times the squared matrix norm on the determinant-one event.
Both the single flow and the product on independent paths satisfy the
required hypotheses uniformly over bounded nonnegative times.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.Sphere
open TraceBrownian TraceSystem

variable {J : Type*}

section Rows

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {G : J → α → AuxSplit.Mat ℂ}

theorem allMoments_vecMul_row (hG : AllMoments μ G) (u : Row) :
    AllMoments μ (fun i ω => u ᵥ* G i ω) := by
  let L : AuxSplit.Mat ℂ →ₗ[ℝ] Row :=
    { toFun := Matrix.vecMul u
      map_add' := fun A B => Matrix.vecMul_add _ _ _
      map_smul' := fun c A => Matrix.vecMul_smul _ _ _ }
  exact allMoments_clm L.toContinuousLinearMap hG

theorem allMoments_vecMul_coord (hG : AllMoments μ G) (u : Row) (j : Fin 2) :
    AllMoments μ (fun i ω => (u ᵥ* G i ω) j) :=
  allMoments_vecMul (v := fun _ _ => u) (fun _ => AllMoments.const _) hG j

theorem allMoments_vecMul_re (hG : AllMoments μ G) (u : Row) (j : Fin 2) :
    AllMoments μ (fun i ω => ((u ᵥ* G i ω) j).re) :=
  allMoments_clm Complex.reCLM (allMoments_vecMul_coord hG u j)

theorem allMoments_vecMul_im (hG : AllMoments μ G) (u : Row) (j : Fin 2) :
    AllMoments μ (fun i ω => ((u ᵥ* G i ω) j).im) :=
  allMoments_clm Complex.imCLM (allMoments_vecMul_coord hG u j)

theorem allMoments_sqLen (hG : AllMoments μ G) (u : Row) :
    AllMoments μ (fun i ω => sqLen (u ᵥ* G i ω)) :=
  ((allMoments_vecMul_coord hG u 0).norm.pow 2).add
    ((allMoments_vecMul_coord hG u 1).norm.pow 2)

/-- Positivity is required only almost surely at each index. The moment
bound is uniform even for an uncountable index set. -/
theorem allMoments_sqLen_inv (hG : AllMoments μ G)
    (hd : ∀ i, ∀ᵐ ω ∂μ, (G i ω).det = 1) (u : Row) (hu : u ≠ 0) :
    (∀ i, ∀ᵐ ω ∂μ, 0 < sqLen (u ᵥ* G i ω)) ∧
      AllMoments μ (fun i ω => (sqLen (u ᵥ* G i ω))⁻¹) := by
  have hs := allMoments_sqLen hG u
  have hb := (AllMoments.const (μ := μ) (J := J) (4 / sqLen u)).mul (hG.norm.pow 2)
  refine ⟨fun i => (hd i).mono fun ω h => sqLen_vecMul_pos (G i ω) u h hu,
    hb.mono (fun i => (hs.meas i).aemeasurable.inv.aestronglyMeasurable) fun i => ?_⟩
  filter_upwards [hd i] with ω h
  rw [Real.norm_of_nonneg (inv_pos.mpr (sqLen_vecMul_pos (G i ω) u h hu)).le,
    Real.norm_eq_abs]
  exact (inv_sqLen_vecMul_le (G i ω) u h hu).trans (le_abs_self _)

theorem allMoments_logLen (hG : AllMoments μ G)
    (hd : ∀ i, ∀ᵐ ω ∂μ, (G i ω).det = 1) (u : Row) (hu : u ≠ 0) :
    AllMoments μ (fun i ω => logLen (u ᵥ* G i ω)) := by
  obtain ⟨hp, hi⟩ := allMoments_sqLen_inv hG hd u hu
  simp only [logLen, div_eq_mul_inv]
  exact ((allMoments_sqLen hG u).log hi hp).mul (AllMoments.const _)

theorem allMoments_blochNum (hG : AllMoments μ G) (u : Row) (j : Fin 3) :
    AllMoments μ (fun i ω => blochNum (u ᵥ* G i ω) j) := by
  have hx := allMoments_vecMul_coord hG u 0
  have hy := allMoments_vecMul_coord hG u 1
  have hz := hx.mul (allMoments_clm Complex.conjCLE.toContinuousLinearMap hy)
  have h₂ := AllMoments.const (μ := μ) (J := J) (2 : ℝ)
  fin_cases j
  · exact h₂.mul (allMoments_clm Complex.reCLM hz)
  · exact h₂.mul (allMoments_clm Complex.imCLM hz)
  · exact (hx.norm.pow 2).sub (hy.norm.pow 2)

theorem allMoments_bloch (hG : AllMoments μ G)
    (hd : ∀ i, ∀ᵐ ω ∂μ, (G i ω).det = 1) (u : Row) (hu : u ≠ 0) (j : Fin 3) :
    AllMoments μ (fun i ω => bloch (u ᵥ* G i ω) j) := by
  simp only [bloch_eq_div, div_eq_mul_inv]
  exact (allMoments_blochNum hG u j).mul (allMoments_sqLen_inv hG hd u hu).2

end Rows

section Flows

variable (r : ℝ)

theorem ae_det_flow {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂prob, (flow r t ω).det = 1 := by
  rw [flow_eq r t ht]
  exact ae_det_G _ _

theorem ae_det_flow_mul {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∀ᵐ w ∂joint, (flow r t w.1 * flow r s w.2).det = 1 := by
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := prob)).ae (ae_det_flow r ht),
    (Measure.quasiMeasurePreserving_snd (μ := prob)).ae (ae_det_flow r hs)] with w ht' hs'
  rw [Matrix.det_mul, ht', hs', one_mul]

variable {t s : J → ℝ} {M : ℝ}

theorem allMoments_flow (ht : ∀ i, 0 ≤ t i ∧ t i ≤ M) :
    AllMoments prob (fun i => flow r (t i)) :=
  allMoments_atTime (spectralD (TraceNodes.target r) 0) (spectralV (TraceNodes.target r))
    (M := M) (fun i => by rw [abs_of_nonneg (ht i).1]; exact (ht i).2)

theorem allMoments_flow_mul (ht : ∀ i, 0 ≤ t i ∧ t i ≤ M) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ M) :
    AllMoments joint (fun i w => flow r (t i) w.1 * flow r (s i) w.2) :=
  (allMoments_flow r ht).fst.mul (allMoments_flow r hs).snd

theorem flow_moments (ht : ∀ i, 0 ≤ t i ∧ t i ≤ M) :
    AllMoments prob (fun i => flow r (t i)) ∧
      ∀ i, ∀ᵐ ω ∂prob, (flow r (t i) ω).det = 1 :=
  ⟨allMoments_flow r ht, fun i => ae_det_flow r (ht i).1⟩

theorem flow_mul_moments (ht : ∀ i, 0 ≤ t i ∧ t i ≤ M) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ M) :
    AllMoments joint (fun i w => flow r (t i) w.1 * flow r (s i) w.2) ∧
      ∀ i, ∀ᵐ w ∂joint, (flow r (t i) w.1 * flow r (s i) w.2).det = 1 :=
  ⟨allMoments_flow_mul r ht hs, fun i => ae_det_flow_mul r (ht i).1 (hs i).1⟩

end Flows
end Hubbard.Sphere
