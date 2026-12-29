module

public import Hubbard.TraceGaugeGrid
public import Hubbard.TraceSpectral
public import Hubbard.TraceNodes
public import Hubbard.TracePerturb
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Axial gauge rotation and its infinitesimal drift

The diagonal phases are `exp(-it/2)` and `exp(it/2)`. Moving this
matrix past the transverse Pauli generators rotates the two real
coefficients by angle `t`. The longitudinal generator is unchanged.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem
open Line
open Insertion (e)

def rot (t : ℝ) : AuxSplit.Mat ℂ := NormedSpace.exp (t • e .z)

def gaugeD (z : ℂ) (d θ : ℝ) (N : ℕ) : AuxSplit.Mat ℂ :=
  (N:ℝ) • (rot (θ / N) - 1) + (spectralD z 0 + d • spectralV z 2) * rot (θ / N)

def gaugeV (z : ℂ) (θ : ℝ) (N : ℕ) (i : Fin 3) : AuxSplit.Mat ℂ :=
  spectralV z i * rot (θ / N)

@[simp] theorem rot_zero : rot 0 = 1 := by simp [rot]

theorem hasDerivAt_rot_zero : HasDerivAt rot (e .z) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (e .z) 0
  rw [zero_smul,NormedSpace.exp_zero,one_mul] at h
  exact h

theorem rot_add (t u : ℝ) : rot (t+u) = rot t * rot u := by
  rw [rot,add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl (e .z)).smul_left t).smul_right u)

theorem rot_diagonal (t : ℝ) :
    rot t = Matrix.diagonal ![Complex.exp (-(t:ℂ)*Complex.I/2),
      Complex.exp ((t:ℂ)*Complex.I/2)] := by
  let v : Fin 2 → ℂ := ![-(t:ℂ)*Complex.I/2, (t:ℂ)*Complex.I/2]
  have he : t • e .z = Matrix.diagonal v := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v,Complex.real_smul,e,Insertion.basis,AuxSplit.aux,
        AuxSplit.twiceAux] <;> ring
  rw [rot,he,Matrix.exp_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  rw [Pi.coe_exp,← Complex.exp_eq_exp_ℂ]
  fin_cases i <;> rfl

theorem tendsto_rot_div (θ : ℝ) :
    Tendsto (fun N : ℕ => rot (θ / N)) atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => θ / (N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,rot_zero] using hasDerivAt_rot_zero.continuousAt.tendsto.comp h

theorem tendsto_rot_diff (θ : ℝ) :
    Tendsto (fun N : ℕ => (N:ℝ) • (rot (θ / N) - 1)) atTop (𝓝 (θ • e .z)) := by
  have hd : HasDerivAt (fun t : ℝ => rot (θ*t)) (θ • e .z) 0 := by
    simpa only [rot,zero_smul,zero_mul,NormedSpace.exp_zero,one_mul,smul_smul,mul_comm θ] using!
      hasDerivAt_exp_smul_const (𝕂 := ℝ) (θ • e .z) 0
  have hi : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  simpa only [Function.comp_def,zero_add,mul_zero,rot_zero,inv_inv,div_eq_mul_inv] using
    hd.tendsto_slope_zero_right.comp hi

theorem tendsto_gaugeD (z : ℂ) (d θ : ℝ) :
    Tendsto (gaugeD z d θ) atTop (𝓝 (spectralD z 0 + d • spectralV z 2 + θ • e .z)) := by
  have h := (tendsto_rot_diff θ).add
    ((tendsto_rot_div θ).const_mul (spectralD z 0 + d • spectralV z 2))
  rw [mul_one,add_comm (θ • e .z)] at h
  exact h

theorem tendsto_gaugeV (z : ℂ) (θ : ℝ) :
    Tendsto (gaugeV z θ) atTop (𝓝 (spectralV z)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  have h := (tendsto_rot_div θ).const_mul (spectralV z i)
  rw [mul_one] at h
  exact h

namespace Gauge

private theorem phase_neg (t : ℝ) :
    Complex.exp (-(t:ℂ)*Complex.I/2) =
      ((Real.cos t:ℂ) - (Real.sin t:ℂ)*Complex.I) * Complex.exp ((t:ℂ)*Complex.I/2) := by
  rw [show -(t:ℂ)*Complex.I/2 = ((-t:ℝ):ℂ)*Complex.I + (t:ℂ)*Complex.I/2 by push_cast; ring,
    Complex.exp_add,Complex.exp_ofReal_mul_I,Real.cos_neg,Real.sin_neg,Complex.ofReal_neg,
    neg_mul,sub_eq_add_neg]

private theorem phase_pos (t : ℝ) :
    Complex.exp ((t:ℂ)*Complex.I/2) =
      ((Real.cos t:ℂ) + (Real.sin t:ℂ)*Complex.I) * Complex.exp (-(t:ℂ)*Complex.I/2) := by
  rw [← Complex.exp_ofReal_mul_I,← Complex.exp_add]
  congr 1
  ring

theorem rot_drift (t : ℝ) (z : ℂ) : rot t * spectralD z 0 = spectralD z 0 * rot t := by
  rw [spectralD,driftBlock,Complex.ofReal_zero,zero_smul,add_zero,
    RingLocalGenerator.squares,Insertion.sum_axes]
  simp only [RingLocalGenerator.basis_square,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
    mul_one,one_mul]

theorem rot_longitudinal (t : ℝ) (z : ℂ) :
    rot t * spectralV z 2 = spectralV z 2 * rot t := by
  rw [rot_diagonal]
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [spectralV,axis,e,Insertion.basis,AuxSplit.aux,AuxSplit.twiceAux,mul_comm]

theorem rot_transverse (t : ℝ) (z : ℂ) (x : Fin 3 → ℝ) :
    rot t * (x 0 • spectralV z 0 + x 1 • spectralV z 1) =
      (turn t x 0 • spectralV z 0 + turn t x 1 • spectralV z 1) * rot t := by
  rw [rot_diagonal]
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [spectralV,axis,e,Insertion.basis,AuxSplit.aux,AuxSplit.twiceAux,turn,Complex.real_smul]
  · rw [← neg_mul,phase_neg]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  · rw [← neg_mul,phase_pos]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring

end Gauge
end Hubbard.TraceSystem
