module

public import Hubbard.TraceSpectral
public import Hubbard.TraceNodes
public import Hubbard.SphereGenerator

/-!
# Bloch coordinates of a complex row and the right action of the noise

The row acts on the Pauli matrices from the left. Thus the skew part
of the direction field has the opposite sign to the column action.
Before dividing by the squared length, all four real coordinates are
quadratic polynomials along a kick.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Sphere
open Line

abbrev Row := Fin 2 → ℂ

def sqLen (u : Row) : ℝ := ‖u 0‖^2 + ‖u 1‖^2

def bloch (u : Row) : Direction :=
  ![2 * (u 0 * star (u 1)).re / sqLen u,
    2 * (u 0 * star (u 1)).im / sqLen u,
    (‖u 0‖^2 - ‖u 1‖^2) / sqLen u]

def logLen (u : Row) : ℝ := Real.log (sqLen u) / 2

def kick (u : Row) (a : Fin 3) (t : ℝ) : Row :=
  u + t • Matrix.vecMul u (TraceSystem.spectralV (TraceNodes.target 1) a)

def rowNoise (n : Direction) (a i : Fin 3) : ℝ :=
  2 * ((if a = i then 1 else 0) - n a * n i) - noise n a i

theorem rowNoise_transpose (n : Direction) (a i : Fin 3) :
    rowNoise n a i = noise n i a := by
  fin_cases a <;> fin_cases i <;> simp [rowNoise,noise] <;> ring

theorem rowNoise_neg (n : Direction) (a i : Fin 3) :
    rowNoise n a i = noise (-n) a i := by
  fin_cases a <;> fin_cases i <;> simp [rowNoise,noise] <;> ring

theorem rowNoise_covariance {n : Direction} (hn : unit n) (i j : Fin 3) :
    ∑ a, rowNoise n a i * rowNoise n a j =
      2 * ((if i = j then 1 else 0) - n i * n j) := by
  have hn' : unit (-n) := by simpa [unit] using hn
  simp only [rowNoise_neg,covariance hn',Pi.neg_apply,neg_mul_neg]

theorem rowNoise_contract {n : Direction} (hn : unit n) (i : Fin 3) :
    ∑ a, n a * rowNoise n a i = 0 := by
  simp only [rowNoise_transpose]
  exact tangent hn i

variable {u v : Row}

theorem sqLen_pos (hu : u ≠ 0) : 0 < sqLen u := by
  by_cases h : u 0 = 0
  · have h' : u 1 ≠ 0 := fun he => hu (by funext i; fin_cases i <;> assumption)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h'))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)) (sq_nonneg _)

/-- Numerators of the three Bloch coordinates. -/
def blochNum (u : Row) : Direction :=
  ![2 * (u 0 * star (u 1)).re, 2 * (u 0 * star (u 1)).im, ‖u 0‖^2 - ‖u 1‖^2]

theorem bloch_eq_div (u : Row) (i : Fin 3) :
    bloch u i = blochNum u i / sqLen u := by fin_cases i <;> rfl

theorem blochNum_eq_mul (hu : u ≠ 0) (i : Fin 3) :
    blochNum u i = sqLen u * bloch u i := by
  rw [bloch_eq_div,mul_div_cancel₀ _ (sqLen_pos hu).ne']

theorem unit_bloch (hu : u ≠ 0) : unit (bloch u) := by
  have h : blochNum u 0 ^ 2 + blochNum u 1 ^ 2 + blochNum u 2 ^ 2 = sqLen u ^ 2 := by
    simp [blochNum,sqLen,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  simp only [blochNum_eq_mul hu,mul_pow,← mul_add] at h
  exact mul_left_cancel₀ (pow_ne_zero 2 (sqLen_pos hu).ne') (h.trans (mul_one _).symm)

/-- Squared Hermitian overlap in terms of the two directions. -/
theorem bloch_overlap (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖u 0 * star (v 0) + u 1 * star (v 1)‖^2 =
      sqLen u * sqLen v * ((1 + ∑ i, bloch u i * bloch v i) / 2) := by
  have h : ‖u 0 * star (v 0) + u 1 * star (v 1)‖^2 =
      (sqLen u * sqLen v + ∑ i, blochNum u i * blochNum v i) / 2 := by
    simp [Fin.sum_univ_three,blochNum,sqLen,Complex.sq_norm,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im]
    ring
  rw [h]
  simp only [blochNum_eq_mul hu,blochNum_eq_mul hv,Fin.sum_univ_three]
  ring

namespace RowCalc

private def velocity (u : Row) : Fin 3 → Row :=
  ![![(1-Complex.I)/2 * u 1, (1-Complex.I)/2 * u 0],
    ![(1+Complex.I)/2 * u 1, -((1+Complex.I)/2) * u 0],
    ![(1-Complex.I)/2 * u 0, -((1-Complex.I)/2) * u 1]]

private theorem vecMul_eq (u : Row) (a : Fin 3) :
    Matrix.vecMul u (TraceSystem.spectralV (TraceNodes.target 1) a) = velocity u a := by
  funext i
  fin_cases a <;> fin_cases i <;>
    simp [Matrix.vecMul,dotProduct,Fin.sum_univ_two,TraceSystem.spectralV,TraceNodes.target,
      TraceSystem.axis,Insertion.e,Insertion.basis,AuxSplit.aux,AuxSplit.twiceAux,velocity] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

def linear (s : ℝ) (v : Direction) : Fin 3 → Direction :=
  ![![s, v 2, -v 1], ![-v 2, s, v 0], ![v 1, -v 0, s]]

theorem linear_eq (hu : u ≠ 0) (a i : Fin 3) :
    linear (sqLen u) (blochNum u) a i =
      sqLen u * (rowNoise (bloch u) a i + bloch u a * bloch u i) := by
  fin_cases a <;> fin_cases i <;>
    simp [linear,blochNum_eq_mul hu,rowNoise,noise,(sqLen_pos hu).ne'] <;> ring

theorem length_poly (u : Row) (a : Fin 3) (t : ℝ) :
    sqLen (kick u a t) = sqLen u + t * blochNum u a + t^2 / 2 * sqLen u := by
  fin_cases a <;>
    simp [kick,vecMul_eq,velocity,blochNum,sqLen,Complex.sq_norm,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im] <;> ring

theorem numerator_poly (u : Row) (a i : Fin 3) (t : ℝ) :
    blochNum (kick u a t) i = blochNum u i + t * linear (sqLen u) (blochNum u) a i +
      t^2 / 2 * ((if a = i then 2 * blochNum u i else 0) - blochNum u i) := by
  fin_cases a <;> fin_cases i <;>
    simp [kick,vecMul_eq,velocity,blochNum,sqLen,linear,Complex.sq_norm,Complex.normSq_apply,
      Complex.mul_re,Complex.mul_im] <;> ring

end RowCalc
end Hubbard.Sphere
