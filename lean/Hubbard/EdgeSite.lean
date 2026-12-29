module

public import Hubbard.EdgePartition
public import Hubbard.FiniteGreenKubo

/-!
# The exact one-site partition function and spin moments
-/

@[expose] public section
noncomputable section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Edge
open Thermal

variable (U μ β : ℝ)

def siteH {L : ℕ} (i : Fin L) : Chain.Space L :=
  (U : ℂ) • interaction c i - (2 * (μ : ℂ)) • charge c i

def siteE {L : ℕ} (i : Fin L) (s : Conf L) : ℝ :=
  U * (((mass s i : ℝ) - 1)^2 / 2 - 1/4) - μ * ((mass s i : ℝ)-1)

theorem siteH_diag {L : ℕ} (i : Fin L) :
    siteH U μ i = Matrix.diagonal (fun s => (siteE U μ i s : ℂ)) := by
  rw [siteH, interaction_eq, charge_eq, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
    Matrix.diagonal_sub]
  congr 1
  funext s
  simp [siteE]; ring

theorem siteH_star {L : ℕ} (i : Fin L) : star (siteH U μ i) = siteH U μ i := by
  rw [siteH_diag]
  apply Matrix.ext
  intro s r
  rw [Matrix.star_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases h : s = r <;> simp [h, Ne.symm]

theorem siteW_diag {L : ℕ} (i : Fin L) :
    boltzmann β (siteH U μ i) =
      Matrix.diagonal (fun s => (Real.exp (-β * siteE U μ i s) : ℂ)) := by
  rw [boltzmann, siteH_diag, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext s
  rw [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ,
    Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]

def singleProbability : ℝ :=
  1 / (1 + Real.exp (-β * U/2) * Real.cosh (β * μ))

theorem singleProbability_pos : 0 < singleProbability U μ β := by
  have hp := Real.cosh_pos (β * μ)
  unfold singleProbability
  positivity

def empty : Conf 1 := ∅
def up : Conf 1 := {(0,.up)}
def down : Conf 1 := {(0,.down)}
def double : Conf 1 := {(0,.up),(0,.down)}

theorem site_sum (f : Conf 1 → ℂ) :
    (∑ s, f s) = f empty + (f up + (f down + f double)) := by
  have hu : (Finset.univ : Finset (Conf 1)) = {empty,up,down,double} := by decide
  rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]

theorem siteZ :
    partition β (siteH U μ (0 : Fin 1)) =
      ((2 * Real.exp (β * U/4) * (1 + Real.exp (-β * U/2) * Real.cosh (β * μ)) : ℝ) : ℂ) := by
  rw [partition, siteW_diag, Matrix.trace, site_sum]
  simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  norm_num [siteE, mass, occ, empty, up, down, double, Real.cosh_eq]
  have ha : Real.exp (-β * (U * (1/4) + μ)) =
      Real.exp (β * U/4) * Real.exp (-β * U/2) * Real.exp (-(β*μ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hb : Real.exp (-β * (U * (1/4) - μ)) =
      Real.exp (β * U/4) * Real.exp (-β * U/2) * Real.exp (β*μ) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  simp only [neg_mul] at ha hb
  rw [ha,hb]
  ring_nf

theorem site_first_moment :
    (boltzmann β (siteH U μ (0 : Fin 1)) * spinZ c 0).trace = 0 := by
  rw [siteW_diag, spin_eq, Matrix.diagonal_mul_diagonal, Matrix.trace, site_sum]
  norm_num [siteE,mass,diff,occ,empty,up,down,double]

theorem site_second_moment :
    (boltzmann β (siteH U μ (0 : Fin 1)) * (spinZ c 0 * spinZ c 0)).trace =
      (singleProbability U μ β / 4 : ℂ) * partition β (siteH U μ (0 : Fin 1)) := by
  rw [siteW_diag, spin_eq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.trace, site_sum, siteZ]
  have hp : 0 < 1 + Real.exp (-β * U/2) * Real.cosh (β*μ) :=
    add_pos one_pos (mul_pos (Real.exp_pos _) (Real.cosh_pos _))
  have hne : ((1 + Real.exp (-β * U/2) * Real.cosh (β*μ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hp.ne'
  rw [singleProbability, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hx (d z : ℂ) (hd : d ≠ 0) :
      1 / d / 4 * (2 * z * d) = z / 2 := by field_simp; ring
  rw [hx _ _ hne]
  norm_num [siteE,mass,diff,occ,empty,up,down,double]
  ring_nf

end Hubbard.Edge

