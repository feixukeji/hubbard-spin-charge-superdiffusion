module

public import Mathlib.Analysis.Complex.Trigonometric

/-! The Fourier characters used in the momentum inner products on the lattice. -/

@[expose] public section
noncomputable section

namespace Hubbard.Line

def phase (k : ℝ) (x : ℤ) : ℂ := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

@[simp] theorem phase_zero_left (x : ℤ) : phase 0 x = 1 := by simp [phase]

@[simp] theorem phase_zero_right (k : ℝ) : phase k 0 = 1 := by simp [phase]

@[simp] theorem phase_add (k : ℝ) (x y : ℤ) : phase k (x + y) = phase k x * phase k y := by
  rw [phase, Int.cast_add, mul_add, Complex.exp_add]
  rfl

@[simp] theorem phase_neg (k : ℝ) (x : ℤ) : phase k (-x) = star (phase k x) := by
  simp [phase, Complex.star_def, ← Complex.exp_conj]

@[simp] theorem norm_phase (k : ℝ) (x : ℤ) : ‖phase k x‖ = 1 := by
  simpa only [phase, Complex.ofReal_mul, Complex.ofReal_intCast, ← mul_assoc] using
    Complex.norm_exp_I_mul_ofReal (k * (x : ℝ))

end Hubbard.Line
