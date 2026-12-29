module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.HasLaw

/-!
# Three independent pre-Brownian motions on one probability space

Kolmogorov extension gives the path law of a single coordinate. The three
coordinate projections on its product space supply every mesh of Gaussian
increments, with no change of probability space as the mesh is refined.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal
open scoped NNReal
namespace Hubbard.TraceBrownian

/-- The coordinate path space with the product measurable structure. -/
abbrev SamplePath := ℝ≥0 → ℝ

def pathLaw : Measure SamplePath :=
  projectiveLimit (α := fun _ : ℝ≥0 => ℝ) projectiveFamily
    isProjectiveMeasureFamily_projectiveFamily

instance pathLaw_isProbabilityMeasure : IsProbabilityMeasure pathLaw := by
  unfold pathLaw
  infer_instance

theorem pathLaw_restrict (I : Finset ℝ≥0) :
    MeasurePreserving (I.restrict (π := fun _ => ℝ)) pathLaw (projectiveFamily I) :=
  ⟨I.measurable_restrict,
    isProjectiveLimit_projectiveLimit isProjectiveMeasureFamily_projectiveFamily I⟩

abbrev Ω : Type := Fin 3 → SamplePath

def prob : Measure Ω := Measure.pi (fun _ : Fin 3 => pathLaw)

instance prob_isProbabilityMeasure : IsProbabilityMeasure prob := by
  unfold prob
  infer_instance

def B (a : Fin 3) (t : ℝ≥0) (ω : Ω) : ℝ := ω a t

@[fun_prop] theorem measurable_B (a : Fin 3) (t : ℝ≥0) : Measurable (B a t) :=
  (measurable_pi_apply t).comp (measurable_pi_apply a)

theorem path_hasLaw (a : Fin 3) : HasLaw (fun ω t => B a t ω) pathLaw prob :=
  (measurePreserving_eval (fun _ : Fin 3 => pathLaw) a).hasLaw

theorem isPreBrownianReal_B (a : Fin 3) : IsPreBrownianReal (B a) prob where
  hasLaw I := (pathLaw_restrict I).hasLaw.comp (path_hasLaw a)

theorem iIndepFun_B : iIndepFun (fun a ω t => B a t ω) prob :=
  iIndepFun_pi (μ := fun _ : Fin 3 => pathLaw) (X := fun _ => id) (fun _ => aemeasurable_id)

theorem B_zero_ae (a : Fin 3) : ∀ᵐ ω ∂prob, B a 0 ω = 0 :=
  (isPreBrownianReal_B a).eval_zero_ae_eq_zero

theorem B_zero_ae_all : ∀ᵐ ω ∂prob, ∀ a : Fin 3, B a 0 ω = 0 :=
  ae_all_iff.mpr B_zero_ae

/-- Increment over the `i`-th interval of the uniform mesh on `[0,1]`. -/
def Δ (N : ℕ) (a : Fin 3) (i : Fin N) : Ω → ℝ :=
  B a (((i.val : ℝ≥0) + 1) / N) - B a ((i.val : ℝ≥0) / N)

@[fun_prop] theorem measurable_Δ (N : ℕ) (a : Fin 3) (i : Fin N) :
    Measurable (Δ N a i) :=
  (measurable_B a _).sub (measurable_B a _)

theorem Δ_hasLaw (N : ℕ) (a : Fin 3) (i : Fin N) :
    HasLaw (Δ N a i) (gaussianReal 0 (1 / (N : ℝ≥0))) prob := by
  rw [Δ, add_div]
  exact ((isPreBrownianReal_B a).shift ((i.val : ℝ≥0) / N)).hasLaw_eval _

theorem iIndepFun_Δ_axis (N : ℕ) (a : Fin 3) : iIndepFun (Δ N a) prob := by
  let t := fun i : Fin (N+1) => (i.val : ℝ≥0) / N
  have ht : Monotone t := fun _ _ hij =>
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Fin.le_def.mp hij)) (by positivity)
  unfold Δ
  simpa only [t, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ, Pi.sub_def] using
    (isPreBrownianReal_B a).hasIndepIncrements N t ht

theorem iIndepFun_Δ_paths (N : ℕ) : iIndepFun (fun a ω i => Δ N a i ω) prob := by
  let increments := fun w : SamplePath => fun i : Fin N =>
    w (((i.val : ℝ≥0) + 1) / N) - w ((i.val : ℝ≥0) / N)
  have hm : Measurable increments := by
    apply measurable_pi_iff.mpr
    intro i
    exact (measurable_pi_apply _).sub (measurable_pi_apply _)
  exact iIndepFun_B.comp (fun _ => increments) (fun _ => hm)

/-- Joint independence of all three directions and all mesh intervals. -/
theorem iIndepFun_Δ (N : ℕ) :
    iIndepFun (fun ai : Fin 3 × Fin N => Δ N ai.1 ai.2) prob :=
  iIndepFun_uncurry' (X := Δ N) (measurable_Δ N) (iIndepFun_Δ_paths N) (iIndepFun_Δ_axis N)

theorem Δ_joint_law (N : ℕ) :
    HasLaw (fun ω (ai : Fin 3 × Fin N) => Δ N ai.1 ai.2 ω)
      (Measure.pi (fun _ : Fin 3 × Fin N => gaussianReal 0 (1 / (N : ℝ≥0)))) prob :=
  (iIndepFun_Δ N).hasLaw_pi (fun ai => Δ_hasLaw N ai.1 ai.2)

end Hubbard.TraceBrownian
