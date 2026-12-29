module

public import Hubbard.LineRotation
public import Hubbard.LineRotationLocal

/-!
# Cartesian spin components under two generating changes of spin basis
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open Spin Yangian

namespace Rotation

def d : ℂ := ((Real.sqrt 2 : ℝ) : ℂ) / 2

@[simp] lemma star_d : star d = d := by simp [d]

@[simp] lemma d_sq : d * d = 1/2 := by
  rw [d, div_mul_div_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

def phaseMatrix : Matrix Spin Spin ℂ := Matrix.of fun i j =>
  match i,j with
  | .up,.up => 1
  | .down,.down => -Complex.I
  | _,_ => 0

def phaseRot : Group := by
  refine ⟨phaseMatrix, ?_, ?_⟩ <;> apply Matrix.ext <;> intro i j <;>
    cases i <;> cases j <;>
    simp [Matrix.mul_apply, Matrix.star_apply, spin_sum, phaseMatrix]

def swapMatrix : Matrix Spin Spin ℂ := Matrix.of fun i j =>
  if i = down ∧ j = down then -d else d

def swapRot : Group := by
  refine ⟨swapMatrix, ?_, ?_⟩ <;> apply Matrix.ext <;> intro i j <;>
    cases i <;> cases j <;>
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, spin_sum] <;>
    simp [swapMatrix] <;>
    norm_num

theorem phase_up (i : ℤ) : spinRotation phaseRot (annihilate i up) = annihilate i up := by
  simp [rotate, spin_sum, phaseRot, phaseMatrix]

theorem phase_down (i : ℤ) :
    spinRotation phaseRot (annihilate i down) = (-Complex.I) • annihilate i down := by
  simp [rotate, spin_sum, phaseRot, phaseMatrix]

theorem swap_up (i : ℤ) :
    spinRotation swapRot (annihilate i up) = d • (annihilate i up + annihilate i down) := by
  simp [rotate, spin_sum, swapRot, swapMatrix, smul_add]

theorem swap_down (i : ℤ) :
    spinRotation swapRot (annihilate i down) = d • (annihilate i up - annihilate i down) := by
  simp [rotate, spin_sum, swapRot, swapMatrix, sub_eq_add_neg]

end Rotation

open Rotation

def axisBilinear (a : Axis) (x y : ℤ) : ChainAlg :=
  match a with
  | .x => (1/2 : ℂ) • (E annihilate x up y down + E annihilate x down y up)
  | .y => (-Complex.I/2) • (E annihilate x up y down - E annihilate x down y up)
  | .z => T3 annihilate x y

theorem spinAxis_eq_bilinear (a : Axis) (x : ℤ) :
    spinAxis a x = axisBilinear a x x := by
  cases a
  · rfl
  · rfl
  · rw [spinAxis, densityOp_eq]; rfl

theorem currentAxis_eq_bilinear (a : Axis) (x : ℤ) :
    currentAxis a x = (-Complex.I) • (axisBilinear a x (x+1) - axisBilinear a (x+1) x) := by
  cases a <;>
    simp only [currentAxis, axisBilinear, J, opp, currentOp_eq, current, spinCurrent, flux, T3] <;>
    module

namespace Rotation
variable (x y : ℤ)

theorem phase_x : spinRotation phaseRot (axisBilinear .x x y) = axisBilinear .y x y := by
  simp only [axisBilinear, E, map_star, map_mul, map_smul, map_add, phase_up, phase_down,
    star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    smul_mul_assoc, mul_smul_comm]
  module

theorem phase_y : spinRotation phaseRot (axisBilinear .y x y) = -axisBilinear .x x y := by
  simp only [axisBilinear, E, map_star, map_mul, map_smul, map_sub, phase_up, phase_down,
    star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
  rw [div_mul_eq_mul_div, neg_mul_neg, Complex.I_mul_I, div_mul_eq_mul_div, neg_mul,
    Complex.I_mul_I]
  module

theorem phase_z : spinRotation phaseRot (axisBilinear .z x y) = axisBilinear .z x y := by
  simp only [axisBilinear, T3, hop, map_star, map_mul, map_smul, map_sub, phase_up,
    phase_down, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    smul_mul_assoc, mul_smul_comm, smul_smul, neg_mul, Complex.I_mul_I, one_smul]

private theorem dd (a b : ChainAlg) :
    star (d • a) * (d • b) = (1/2 : ℂ) • (star a * b) := by
  rw [star_smul, star_d, smul_mul_assoc, mul_smul_comm, smul_smul, d_sq]

theorem swap_x : spinRotation swapRot (axisBilinear .x x y) = axisBilinear .z x y := by
  simp only [axisBilinear, T3, hop, E, map_star, map_mul, map_smul, map_add,
    swap_up, swap_down, dd, star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub]
  module

theorem swap_y : spinRotation swapRot (axisBilinear .y x y) = -axisBilinear .y x y := by
  simp only [axisBilinear, E, map_star, map_mul, map_smul, map_sub,
    swap_up, swap_down, dd, star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub]
  module

theorem swap_z : spinRotation swapRot (axisBilinear .z x y) = axisBilinear .x x y := by
  simp only [axisBilinear, T3, hop, E, map_star, map_mul, map_smul, map_sub,
    swap_up, swap_down, dd, star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub]
  module

end Rotation
end Hubbard.Line
