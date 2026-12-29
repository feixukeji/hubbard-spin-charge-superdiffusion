module

public import Hubbard.SphereIncrement
public import Hubbard.TraceExpansion
public import Hubbard.TraceUniform
public import Hubbard.TraceSemigroup
public import Hubbard.TraceDet

/-!
# A complex row driven by a fresh Brownian path

The initial row depends on the first path. The time increment, its
linear noise, and the lifted second and third coefficients use the
second path. Integrating the quadratic term over that path gives
right multiplication by the drift matrix.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator ENNReal
namespace Hubbard.Sphere
open TraceBrownian TraceReplica TraceSystem

variable {J : Type*}

theorem allMoments_clm {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {X : J → α → E}
    (p : E →L[ℝ] F) (h : AllMoments μ X) :
    AllMoments μ (fun i ω => p (X i ω)) := by
  have hb := (AllMoments.const (J := J) (μ := μ) ‖p‖).mul h.norm
  refine hb.mono (fun i => p.continuous.comp_aestronglyMeasurable (h.meas i))
    fun i => ae_of_all _ fun ω => ?_
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact p.le_opNorm _

section Matrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- Continuous coefficients on a bounded real parameter range give a
common moment bound for the entire family of solutions. -/
private theorem solution_moments {A : ℝ → Matrix ι ι ℂ}
    {B : ℝ → Fin 3 → Matrix ι ι ℂ} (hA : Continuous A) (hB : Continuous B)
    {t : J → ℝ} {M : ℝ} (ht : ∀ i, |t i| ≤ M) :
    AllMoments prob (fun i => solution (A (t i)) (B (t i))) := by
  have hK : IsCompact (Set.Icc (-M) M) := isCompact_Icc
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (hA.prodMk hB).continuousOn
  refine AllMoments.of_lpNorm fun n hn => ?_
  obtain ⟨C,_,hc⟩ := uniform_lpNorm_solution (ι := ι) R n hn
  refine ⟨C,fun i => ?_⟩
  have hi : ‖(A (t i), B (t i))‖ ≤ R := hR _ (abs_le.mp (ht i))
  exact hc _ _ ((norm_fst_le _).trans hi) fun b =>
    (norm_le_pi_norm _ b).trans ((norm_snd_le _).trans hi)

variable (D : Matrix ι ι ℂ) (V : Fin 3 → Matrix ι ι ℂ)

theorem allMoments_atTime {t : J → ℝ} {M : ℝ} (ht : ∀ i, |t i| ≤ M) :
    AllMoments prob (fun i => atTime D V (t i)) :=
  solution_moments (A := fun s : ℝ => s • D) (B := fun s b => Real.sqrt s • V b)
    (by fun_prop) (by fun_prop) ht

theorem allMoments_remainder3_of_bounded {t : J → ℝ} {M : ℝ} (ht : ∀ i, |t i| ≤ M) :
    AllMoments prob (fun i => remainder3 D V (t i)) :=
  allMoments_clm (Expansion.project (ι := ι) (0 : Fin 4) 3)
    (solution_moments (continuous_rem3D D) (continuous_rem3V V) ht)

theorem allMoments_remainder3 (a : J → Size) :
    AllMoments prob (fun i => remainder3 D V (a i).val) :=
  allMoments_remainder3_of_bounded D V (Increment.size a)

theorem allMoments_remainder_zero :
    AllMoments prob (fun _ : J => remainder D V 0) :=
  allMoments_clm (Expansion.project (ι := ι) (0 : Fin 3) 2)
    (AllMoments.fixed (memLp_solution_matrix (remD D 0) (remV V 0)))

end Matrices

theorem allMoments_vecMul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {v : J → α → Row} {A : J → α → AuxSplit.Mat ℂ}
    (hv : ∀ l, AllMoments μ (fun i ω => v i ω l)) (hA : AllMoments μ A) (j : Fin 2) :
    AllMoments μ (fun i ω => Matrix.vecMul (v i ω) (A i ω) j) := by
  change AllMoments μ (fun i ω => ∑ l, v i ω l * A i ω l j)
  refine AllMoments.sum univ (Z := fun l i ω => v i ω l * A i ω l j) fun l _ => ?_
  exact (hv l).mul (allMoments_clm (Matrix.entryLinearMap ℝ ℂ l j).toContinuousLinearMap hA)

theorem allMoments_vecMul_atTime (v : Row) (D : AuxSplit.Mat ℂ) (V : Fin 3 → AuxSplit.Mat ℂ)
    {t : J → ℝ} {M : ℝ} (ht : ∀ i, |t i| ≤ M) (j : Fin 2) :
    AllMoments prob (fun i ω => Matrix.vecMul v (atTime D V (t i) ω) j) :=
  allMoments_vecMul (v := fun _ _ => v) (fun _ => AllMoments.const _)
    (allMoments_atTime D V ht) j

variable (a : J → Size) (u : J → Ω → Row)
  (D : AuxSplit.Mat ℂ) (V : Fin 3 → AuxSplit.Mat ℂ)

def rowStep (i : J) (w : Ω × Ω) : Row :=
  Matrix.vecMul (u i w.1) (atTime D V ((a i).val^2) w.2)

theorem allMoments_rowStep (hu : ∀ l, AllMoments prob (fun i ω => u i ω l)) (j : Fin 2) :
    AllMoments joint (fun i w => rowStep a u D V i w j) := by
  have ht (i : J) : |(a i).val^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (a i).2.1.le (a i).2.2
  exact allMoments_vecMul (v := fun i w => u i w.1) (fun l => (hu l).fst)
    (allMoments_atTime D V ht).snd j

namespace RowStep

/-- For a fixed initial row this is a continuous real-linear measurement
of the matrix increment. -/
def eval (v : Row) (j : Fin 2) (p : ℂ →L[ℝ] ℝ) : AuxSplit.Mat ℂ →L[ℝ] ℝ :=
  p.comp (LinearMap.toContinuousLinearMap
    { toFun := fun A => Matrix.vecMul v A j
      map_add' := by intro A B; rw [Matrix.vecMul_add]; rfl
      map_smul' := by intro c A; rw [Matrix.vecMul_smul]; rfl })

theorem integral_quadratic (v : Row) (j : Fin 2) (p : ℂ →L[ℝ] ℝ) :
    (∫ η, p (Matrix.vecMul v (remainder D V 0 η) j) ∂prob) = p (Matrix.vecMul v D j) :=
  ((eval v j p).integral_comp_comm (integrable_remainder D V 0)).trans
    (congrArg (eval v j p) (integral_remainder_zero D V))

private theorem noise_moments (hu : ∀ l, AllMoments prob (fun i ω => u i ω l))
    (j : Fin 2) (p : ℂ →L[ℝ] ℝ) :
    AllMoments joint (fun i w =>
      linear (fun b => p (Matrix.vecMul (u i w.1) (V b) j)) w.2) := by
  unfold linear
  refine AllMoments.sum (μ := joint) (J := J) (E := ℝ) (univ : Finset (Fin 3)) (Z := fun b i w =>
    p (Matrix.vecMul (u i w.1) (V b) j) * W b 1 w.2) fun b _ => ?_
  have hv := allMoments_vecMul (v := u) hu (AllMoments.const (V b)) j
  have hw : AllMoments prob (fun _ : J => W b 1) :=
    AllMoments.fixed fun _ _ => W_mem b _ (by finiteness)
  exact (allMoments_clm p hv).fst.mul hw.snd

private theorem project_step (v : Row) (j : Fin 2) (p : ℂ →L[ℝ] ℝ)
    (c : ℝ) (η : Ω) (A B : AuxSplit.Mat ℂ) :
    p (Matrix.vecMul v (1 + c • (∑ b, W b 1 η • V b) + c^2 • A + c^3 • B) j) =
      p (v j) + c * linear (fun b => p (Matrix.vecMul v (V b) j)) η +
        c^2 * p (Matrix.vecMul v A j) + c^3 * p (Matrix.vecMul v B j) := by
  simp only [Matrix.vecMul_add,Matrix.vecMul_smul,Matrix.vecMul_one,Matrix.vecMul_sum,
    Pi.add_apply,Pi.smul_apply,Finset.sum_apply,map_add,map_smul,map_sum,smul_eq_mul,linear]
  rw [show (∑ b, W b 1 η * p (Matrix.vecMul v (V b) j)) =
      ∑ b, p (Matrix.vecMul v (V b) j) * W b 1 η from sum_congr rfl fun _ _ => mul_comm ..]

end RowStep

/-- The projected row increment has linear coefficients `u V_b` and
conditional drift `u D` in the original order of the matrix product. -/
theorem increment_rowStep (hu : ∀ l, AllMoments prob (fun i ω => u i ω l))
    (j : Fin 2) (p : ℂ →L[ℝ] ℝ) :
    Increment a (fun i w => p (rowStep a u D V i w j))
      (fun i ω => p (u i ω j))
      (fun i ω b => p (Matrix.vecMul (u i ω) (V b) j))
      (fun i ω => p (Matrix.vecMul (u i ω) D j)) := by
  let Q := fun (i : J) (w : Ω × Ω) => p (Matrix.vecMul (u i w.1) (remainder D V 0 w.2) j)
  let R := fun (i : J) (w : Ω × Ω) =>
    p (Matrix.vecMul (u i w.1) (remainder3 D V (a i).val w.2) j)
  have hQ : AllMoments joint Q := allMoments_clm p
    (allMoments_vecMul (v := fun i w => u i w.1) (fun l => (hu l).fst)
      (allMoments_remainder_zero (J := J) D V).snd j)
  have hR : AllMoments joint R := allMoments_clm p
    (allMoments_vecMul (v := fun i w => u i w.1) (fun l => (hu l).fst)
      (allMoments_remainder3 D V a).snd j)
  refine ⟨Q,⟨(allMoments_clm p (hu j)).fst,RowStep.noise_moments u V hu j p,hQ,R,hR,?_⟩,
    fun i => ae_of_all _ fun ω => RowStep.integral_quadratic D V (u i ω) j p⟩
  intro i
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := prob)).ae
    (ae_solution_expansion3 D V (a i).val)] with w hw
  rw [rowStep,atTime,Real.sqrt_sq (a i).2.1.le,hw]
  exact RowStep.project_step V _ _ _ _ _ _ _

end Hubbard.Sphere
