module

public import Hubbard.SphereRowStep
public import Hubbard.SphereIncrementCalc

/-!
# Quadratic observables of a row increment

For a quadratic observable the odd part along a line is its linear
coefficient, and the even part minus the initial value is its quadratic
coefficient. The conditional drift consists of the linear coefficient
along the drift plus the quadratic coefficients along the three noises.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
namespace Hubbard.Sphere.Raw
open TraceBrownian

def first (x v : Row) : (Row → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (f (x+v) - f (x-v)) / 2
  map_add' := by intros; simp only [Pi.add_apply]; ring
  map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

def second (x v : Row) : (Row → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (f (x+v) + f (x-v)) / 2 - f x
  map_add' := by intros; simp only [Pi.add_apply]; ring
  map_smul' := by intros; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem first_apply (x v : Row) (f : Row → ℝ) :
    first x v f = (f (x+v) - f (x-v)) / 2 := rfl

theorem second_apply (x v : Row) (f : Row → ℝ) :
    second x v f = (f (x+v) + f (x-v)) / 2 - f x := rfl

variable {J : Type*} (a : J → Size) (u : J → Ω → Row)
  (D : AuxSplit.Mat ℂ) (V : Fin 3 → AuxSplit.Mat ℂ)

def drift (x : Row) : (Row → ℝ) →ₗ[ℝ] ℝ :=
  first x (Matrix.vecMul x D) + ∑ j, second x (Matrix.vecMul x (V j))

theorem drift_apply (x : Row) (f : Row → ℝ) :
    drift D V x f = first x (Matrix.vecMul x D) f + ∑ j, second x (Matrix.vecMul x (V j)) f := by
  simp only [drift,LinearMap.add_apply,LinearMap.sum_apply]

def Rule (f : Row → ℝ) : Prop :=
  Increment a (fun i w => f (rowStep a u D V i w)) (fun i ω => f (u i ω))
    (fun i ω j => first (u i ω) (Matrix.vecMul (u i ω) (V j)) f)
    (fun i ω => drift D V (u i ω) f)

namespace Rule
variable {a u D V} {f g : Row → ℝ}

theorem add (hf : Rule a u D V f) (hg : Rule a u D V g) : Rule a u D V (f+g) := by
  simp only [Rule,Pi.add_apply,map_add]
  exact Increment.add hf hg

theorem sub (hf : Rule a u D V f) (hg : Rule a u D V g) : Rule a u D V (f-g) := by
  simp only [Rule,Pi.sub_apply,map_sub]
  exact Increment.sub hf hg

theorem scale (hf : Rule a u D V f) (c : ℝ) : Rule a u D V (c • f) := by
  simp only [Rule,Pi.smul_apply,map_smul,smul_eq_mul]
  exact Increment.scale hf c

end Rule

variable (hu : ∀ j : Fin 2, AllMoments prob (fun i ω => u i ω j))
include hu

theorem product (j k : Fin 2) (p q : ℂ →L[ℝ] ℝ) :
    Rule a u D V (fun x => p (x j) * q (x k)) := by
  have hp := increment_rowStep a u D V hu j p
  have hq := increment_rowStep a u D V hu k q
  refine (hp.mul hq).replace (fun _ => ae_of_all _ fun _ => ?_)
    (fun _ => ae_of_all _ fun _ => ?_)
  · funext b
    simp only [first_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,map_add,map_sub]
    ring
  · simp only [drift_apply,first_apply,second_apply,inner3,Fin.sum_univ_three,
      Pi.add_apply,Pi.sub_apply,map_add,map_sub]
    ring

theorem entry_sq (j : Fin 2) : Rule a u D V (fun x => ‖x j‖^2) := by
  have he (x : Row) : ‖x j‖^2 = (x j).re * (x j).re + (x j).im * (x j).im := by
    rw [Complex.sq_norm,Complex.normSq_apply]
  simp_rw [he]
  exact (product a u D V hu j j Complex.reCLM Complex.reCLM).add
    (product a u D V hu j j Complex.imCLM Complex.imCLM)

theorem length_rule : Rule a u D V sqLen :=
  (entry_sq a u D V hu 0).add (entry_sq a u D V hu 1)

theorem numerator_rule (k : Fin 3) : Rule a u D V (fun x => blochNum x k) := by
  fin_cases k
  · have he (x : Row) : blochNum x 0 =
        2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) := by
      simp [blochNum,Complex.mul_re]
    change Rule a u D V (fun x => blochNum x 0)
    simp_rw [he]
    exact ((product a u D V hu 0 1 Complex.reCLM Complex.reCLM).add
      (product a u D V hu 0 1 Complex.imCLM Complex.imCLM)).scale 2
  · have he (x : Row) : blochNum x 1 =
        2 * ((x 0).im * (x 1).re - (x 0).re * (x 1).im) := by
      simp [blochNum,Complex.mul_im]
      ring
    change Rule a u D V (fun x => blochNum x 1)
    simp_rw [he]
    exact ((product a u D V hu 0 1 Complex.imCLM Complex.reCLM).sub
      (product a u D V hu 0 1 Complex.reCLM Complex.imCLM)).scale 2
  · exact (entry_sq a u D V hu 0).sub (entry_sq a u D V hu 1)

end Hubbard.Sphere.Raw
