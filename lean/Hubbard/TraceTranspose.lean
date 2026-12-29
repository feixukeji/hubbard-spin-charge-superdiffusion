module

public import Hubbard.TraceMultiLaw
public import Hubbard.TraceSplitLawLimit
public import Hubbard.TraceTranslation
import Hubbard.TraceSplitLaw
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint transpose symmetry of the spectral flow and its endpoint

Transpose reflects the second Pauli coordinate in each Euler step and
reverses the order of the steps. The transformed Gaussian grid has the
same law, and the longitudinal endpoint is unchanged pathwise.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica Line

namespace TransposeGrid

def reflect (x : Fin 3 → ℝ) (a : Fin 3) : ℝ := if a = 1 then -x a else x a

@[fun_prop] theorem measurable_reflect : Measurable reflect := by
  refine measurable_pi_iff.mpr fun a => ?_
  have ha : Measurable (fun x : Fin 3 → ℝ => x a) := measurable_pi_apply a
  by_cases h : a = 1
  · simp only [reflect, ite_eq_left h]
    exact ha.neg
  · simpa only [reflect, ite_eq_right h] using ha

theorem reflect_law (N : ℕ) : HasLaw reflect (noiseLaw N) (noiseLaw N) := by
  let μ := gaussianReal 0 (1 / (N : ℝ≥0))
  let f := fun (a : Fin 3) (u : ℝ) => if a = 1 then -u else u
  have hm (a : Fin 3) : Measurable (f a) := by
    by_cases h : a = 1 <;> simp only [f, h, ↓reduceIte] <;> fun_prop
  have he (a : Fin 3) : μ.map (f a) = μ := by
    by_cases h : a = 1
    · simp [f, h, μ, gaussianReal_map_neg]
    · simp [f, h]
  refine ⟨measurable_reflect.aemeasurable, ?_⟩
  change (Measure.pi (fun _ : Fin 3 => μ)).map (fun x a => f a (x a)) =
    Measure.pi (fun _ : Fin 3 => μ)
  rw [Measure.pi_map_pi (f := f) (fun i => (hm i).aemeasurable)]
  simp_rw [he]

def reverseReflect (N : ℕ) (x : Split.Grid N) (i : Fin N) := reflect (x i.rev)

theorem reverseReflect_law (N : ℕ) :
    HasLaw (reverseReflect N) (gridLaw N) (gridLaw N) := by
  have hi : iIndepFun (fun i (x : Split.Grid N) => x i) (gridLaw N) :=
    iIndepFun_pi (μ := fun _ : Fin N => noiseLaw N) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hr : iIndepFun (fun (i : Fin N) (x : Split.Grid N) => x i.rev) (gridLaw N) :=
    hi.precomp Fin.revPerm.injective
  have h := hr.comp (fun _ => reflect) (fun _ => measurable_reflect)
  exact h.hasLaw_pi fun i => (reflect_law N).comp
    (measurePreserving_eval (fun _ : Fin N => noiseLaw N) i.rev).hasLaw

theorem endpoint_reverseReflect (N : ℕ) (x : Split.Grid N) :
    endpoint N (reverseReflect N x) = endpoint N x :=
  Equiv.sum_comp Fin.revPerm (fun i => x i 2)

theorem transpose_basis (a : Fin 3) :
    (Insertion.e (axis a))ᵀ = if a = 1 then -Insertion.e (axis a) else Insertion.e (axis a) := by
  apply Matrix.ext
  intro i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [axis, Insertion.e, Insertion.basis, AuxSplit.aux, AuxSplit.twiceAux]

theorem transpose_spectralD (z : ℂ) (ξ : ℝ) : (spectralD z ξ)ᵀ = spectralD z ξ := by
  have hz : (Insertion.e .z)ᵀ = Insertion.e .z := transpose_basis 2
  simp only [spectralD, driftBlock, RingLocalGenerator.squares, Insertion.sum_axes,
    RingLocalGenerator.basis_square, Matrix.transpose_smul, Matrix.transpose_add,
    Matrix.transpose_one, hz]

private theorem step_as_sum (A : AuxSplit.Mat ℂ) (V : Fin 3 → AuxSplit.Mat ℂ)
    (N : ℕ) (x : Fin 3 → ℝ) :
    step A V N x = 1 + (N:ℂ)⁻¹ • A + ∑ a, (x a:ℂ) • V a := by
  ext i j
  simp only [step, Matrix.of_apply, affine, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]

theorem step_reflect (z : ℂ) (ξ : ℝ) (N : ℕ) (x : Fin 3 → ℝ) :
    step (spectralD z ξ) (spectralV z) N (reflect x) =
      (step (spectralD z ξ) (spectralV z) N x)ᵀ := by
  rw [step_as_sum, step_as_sum, Matrix.transpose_add, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_smul, transpose_spectralD, Matrix.transpose_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun a _ => ?_)
  by_cases h : a = 1 <;>
    simp only [reflect, spectralV, Matrix.transpose_smul, transpose_basis, h, ↓reduceIte,
      Complex.ofReal_neg, neg_smul, smul_neg]

theorem transpose_prod {N : ℕ} (A : Fin N → AuxSplit.Mat ℂ) :
    (List.ofFn A).prodᵀ = (List.ofFn fun i => (A i.rev)ᵀ).prod := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Matrix.transpose_mul, ih,
      List.ofFn_succ_last (f := fun i : Fin (n+1) => (A i.rev)ᵀ),
      List.prod_append, List.prod_singleton]
    simp only [Fin.rev_castSucc, Fin.rev_last]

def read (z : ℂ) (ξ : ℝ) (N : ℕ) (x : Split.Grid N) : AuxSplit.Mat ℂ × ℝ :=
  ((List.ofFn fun i => step (spectralD z ξ) (spectralV z) N (x i)).prod, endpoint N x)

@[fun_prop] theorem measurable_read (z : ℂ) (ξ : ℝ) (N : ℕ) : Measurable (read z ξ N) := by
  refine Measurable.prodMk ?_ (measurable_endpoint N)
  apply Measurable.of_eval_matrix
  intro i j
  simp_rw [matrix_prod_paths]
  refine Finset.measurable_fun_sum _ fun p _ => Measurable.mul ?_ measurable_const
  exact Finset.measurable_fun_prod _ fun k _ =>
    (measurable_affine _ _ _ _).comp (measurable_pi_apply k)

def flip (p : AuxSplit.Mat ℂ × ℝ) := (p.1ᵀ, p.2)

theorem continuous_flip : Continuous flip :=
  continuous_fst.matrix_transpose.prodMk continuous_snd

theorem read_reverseReflect (z : ℂ) (ξ : ℝ) (N : ℕ) (x : Split.Grid N) :
    read z ξ N (reverseReflect N x) = flip (read z ξ N x) := by
  rw [read, endpoint_reverseReflect]
  simp only [flip, read, reverseReflect, step_reflect, transpose_prod]

/-- Exact joint symmetry before passage to the dyadic limit. -/
theorem euler_law (z : ℂ) (ξ : ℝ) (N : ℕ) :
    IdentDistrib (Split.jointEuler (spectralD z ξ) (spectralV z) 2 N)
      (flip ∘ Split.jointEuler (spectralD z ξ) (spectralV z) 2 N) prob prob := by
  have h := ((inc_joint_law N).identDistrib
    ((reverseReflect_law N).comp (inc_joint_law N))).comp (measurable_read z ξ N)
  simp only [Function.comp_def, read_reverseReflect] at h
  exact h

end TransposeGrid

theorem transpose_law (z : ℂ) (ξ : ℝ) :
    IdentDistrib (fun ω => (G z ξ ω, m ω)) (fun ω => ((G z ξ ω)ᵀ, m ω)) prob prob := by
  have hm := Split.measurable_jointSolution (spectralD z ξ) (spectralV z) 2
  have ht := Split.ae_tendsto_jointEuler (spectralD z ξ) (spectralV z) 2
  have hc := TransposeGrid.continuous_flip
  exact Split.identDistrib_of_ae_limits (fun n => TransposeGrid.euler_law z ξ (2^n))
    hm.aemeasurable (hc.measurable.comp hm).aemeasurable ht
    (ht.mono fun _ h => (hc.tendsto _).comp h)

theorem transpose_flow (r t : ℝ) (ht : 0 ≤ t) :
    IdentDistrib (fun ω => (flow r t ω, markTime t ω))
      (fun ω => ((flow r t ω)ᵀ, markTime t ω)) prob prob := by
  rw [flow_eq r t ht]
  exact (transpose_law (TraceNodes.target (r * Real.sqrt t)) 0).comp
    (show Measurable (fun p : AuxSplit.Mat ℂ × ℝ => (p.1, Real.sqrt t * p.2)) by fun_prop)

/-- For a transpose-invariant observable, either independent half can carry the mark. -/
theorem integral_markTime_swap (r t : ℝ) (ht : 0 ≤ t) (F : AuxSplit.Mat ℂ → ℝ)
    (hF : Measurable F) (hs : ∀ g, F gᵀ = F g) :
    (∫ w : Ω × Ω, markTime t w.2 * F (flow r t w.1 * flow r t w.2) ∂prob.prod prob) =
      ∫ w : Ω × Ω, markTime t w.1 * F (flow r t w.1 * flow r t w.2) ∂prob.prod prob := by
  have hm : Measurable (fun p : (AuxSplit.Mat ℂ × ℝ) × (AuxSplit.Mat ℂ × ℝ) =>
      p.2.2 * F (p.1.1 * p.2.1)) := by fun_prop
  have h : (∫ w : Ω × Ω, markTime t w.2 * F (flow r t w.1 * flow r t w.2) ∂prob.prod prob) =
      ∫ w : Ω × Ω, markTime t w.2 * F ((flow r t w.1)ᵀ * (flow r t w.2)ᵀ) ∂prob.prod prob :=
    ((Split.independent_copies (transpose_flow r t ht)).comp hm).integral_eq
  simp only [← Matrix.transpose_mul, hs] at h
  exact h.trans (integral_prod_swap (μ := prob) (ν := prob) (fun w : Ω × Ω =>
    markTime t w.1 * F (flow r t w.1 * flow r t w.2)))

end Hubbard.TraceSystem
