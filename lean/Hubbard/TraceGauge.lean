module

public import Hubbard.TraceGaugeRotation
public import Hubbard.TraceExpansionBlocks

/-!
# A finite-grid gauge identity with the Brownian endpoint

Each corrected Euler factor is a translated step followed by a rotation.
After `i` steps the accumulated angle is `i*θ/N`. Moving that rotation
past the next step acts only on its transverse noise. This deterministic
change of grid preserves its law and fixes the endpoint pathwise.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica

namespace Gauge

variable (z : ℂ) (d θ : ℝ) (N : ℕ)

theorem step_translate (x : Fin 3 → ℝ) :
    step (spectralD z 0 + d • spectralV z 2) (spectralV z) N x =
      step (spectralD z 0) (spectralV z) N (fun j => x j + if j = 2 then d / N else 0) := by
  apply Matrix.ext
  intro i j
  simp [step,affine,Fin.sum_univ_three,Complex.real_smul]
  ring

theorem step_factor (hN : 1 ≤ N) (x : Fin 3 → ℝ) :
    step (gaugeD z d θ N) (gaugeV z θ N) N x =
      step (spectralD z 0 + d • spectralV z 2) (spectralV z) N x * rot (θ / N) := by
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [Expansion.step_eq,Expansion.step_eq,gaugeD,smul_add,inv_smul_smul₀ hn]
  conv_rhs => rw [add_mul,add_mul,one_mul,Finset.sum_mul]
  simp only [gaugeV,smul_mul_assoc]
  abel

theorem rot_step (t : ℝ) (x : Fin 3 → ℝ) :
    rot t * step (spectralD z 0 + d • spectralV z 2) (spectralV z) N x =
      step (spectralD z 0 + d • spectralV z 2) (spectralV z) N (turn t x) * rot t := by
  have hD : rot t * (spectralD z 0 + d • spectralV z 2) =
      (spectralD z 0 + d • spectralV z 2) * rot t := by
    rw [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,rot_drift,rot_longitudinal]
  have hV : rot t * (∑ i, x i • spectralV z i) =
      (∑ i, turn t x i • spectralV z i) * rot t := by
    rw [Fin.sum_univ_three,Fin.sum_univ_three,mul_add,add_mul,rot_transverse,turn_last,
      mul_smul_comm,smul_mul_assoc,rot_longitudinal]
  rw [Expansion.step_eq,Expansion.step_eq,mul_add,add_mul,hV,
    mul_add,add_mul,mul_one,one_mul,mul_smul_comm,smul_mul_assoc,hD]

/-- The mesh size in the coefficients is fixed while the length of
the ordered prefix varies. -/
private theorem prefix_product (hN : 1 ≤ N) {m : ℕ} (x : Fin m → Fin 3 → ℝ) :
    (List.ofFn fun i => step (gaugeD z d θ N) (gaugeV z θ N) N (x i)).prod =
      (List.ofFn fun i => step (spectralD z 0 + d • spectralV z 2) (spectralV z) N
        (turn ((i.val:ℝ) * (θ / N)) (x i))).prod * rot ((m:ℝ) * (θ / N)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ',List.prod_concat,List.ofFn_succ',List.prod_concat,
      ih (fun i => x i.castSucc),step_factor z d θ N hN]
    simp only [Fin.val_last,Fin.val_castSucc,Nat.cast_succ,add_mul,one_mul,rot_add]
    rw [mul_assoc,← mul_assoc (rot ((m:ℝ) * (θ / N))),rot_step]
    simp only [mul_assoc]

def angles (θ : ℝ) (N : ℕ) (i : Fin N) := (i.val:ℝ) * (θ / N)

theorem grid_product (hN : 1 ≤ N) (x : Fin N → Fin 3 → ℝ) :
    (List.ofFn fun i => step (gaugeD z d θ N) (gaugeV z θ N) N (x i)).prod =
      (List.ofFn fun i => step (spectralD z 0) (spectralV z) N
        (translateGrid N d (turnGrid N (angles θ N) x) i)).prod * rot θ := by
  rw [prefix_product z d θ N hN,mul_div_cancel₀ θ
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN) : (N:ℝ) ≠ 0)]
  simp only [step_translate]
  rfl

private theorem measurable_product :
    Measurable (fun x : Fin N → Fin 3 → ℝ =>
      (List.ofFn fun i => step (spectralD z 0) (spectralV z) N (x i)).prod) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp_rw [matrix_prod_paths]
  refine Finset.measurable_fun_sum _ fun p _ => Measurable.mul ?_ measurable_const
  exact Finset.measurable_fun_prod _ fun l _ =>
    (measurable_affine _ _ _ _).comp (measurable_pi_apply l)

end Gauge

theorem gauge_step (z : ℂ) (d θ : ℝ) (N : ℕ) (hN : 1 ≤ N) (x : Fin 3 → ℝ) :
    step (gaugeD z d θ N) (gaugeV z θ N) N x =
      step (spectralD z 0) (spectralV z) N (fun j => x j + if j = 2 then d / N else 0) *
        rot (θ / N) := by
  rw [Gauge.step_factor z d θ N hN,Gauge.step_translate]

/-- The two Euler products have the same joint law with the original,
untranslated longitudinal endpoint. -/
theorem gauge_law (z : ℂ) (d θ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    IdentDistrib
      (fun x : Fin N → Fin 3 → ℝ =>
        ((List.ofFn fun i => step (gaugeD z d θ N) (gaugeV z θ N) N (x i)).prod, endpoint N x))
      (fun x : Fin N → Fin 3 → ℝ =>
        ((List.ofFn fun i => step (spectralD z 0) (spectralV z) N
          (translateGrid N d x i)).prod * rot θ, endpoint N x))
      (gridLaw N) (gridLaw N) := by
  let F := fun x : Fin N → Fin 3 → ℝ =>
    ((List.ofFn fun i => step (spectralD z 0) (spectralV z) N
      (translateGrid N d x i)).prod * rot θ, endpoint N x)
  have hm : Measurable F :=
    (((Gauge.measurable_product z N).comp (measurable_translateGrid N d)).mul
      measurable_const).prodMk (measurable_endpoint N)
  have h := ((Gauge.turnGrid_hasLaw N (Gauge.angles θ N)).identDistrib HasLaw.id).comp hm
  simp only [Function.comp_def,F,Gauge.endpoint_turnGrid,id_eq] at h
  simp_rw [Gauge.grid_product z d θ N hN]
  exact h

end Hubbard.TraceSystem
