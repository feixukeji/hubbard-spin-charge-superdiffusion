module

public import Hubbard.LineCore
public import Hubbard.ExpLocality
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring

/-!
# Complex-time dynamics of window Hamiltonians

One integer index denotes an on-site term and its bond to the right, so a
window of interaction indices `[x-r,x+r]` acts on the sites `[x-r,x+r+1]`.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

/-- A symmetric finite interval of interaction indices. -/
def window (x : ℤ) (r : ℕ) : Finset ℤ := Finset.Icc (x - (r : ℤ)) (x + r)

/-- Bound for either density channel, uniform over the complex time disk of
radius `T`. -/
def dynBound (p : Model) (T : ℝ) : ℝ :=
  2 * ExpLocality.bound (T * strength p.U p.μ p.h)

theorem dynBound_pos (p : Model) (T : ℝ) : 0 < dynBound p T :=
  mul_pos (by norm_num) (ExpLocality.bound_pos _)

theorem mem_window {i x : ℤ} {r : ℕ} : i ∈ window x r ↔ |i - x| ≤ (r : ℤ) := by
  rw [window, Finset.mem_Icc, abs_le]
  omega

@[simp] theorem window_zero_left (r : ℕ) : window 0 r = box r := by
  simp [window, box]

variable (p : Model) (z w : ℂ) (n : ℕ) (S : Finset ℤ)

theorem conj_evolve (t : ℝ) (X : Mat n) :
    conj p (Complex.I * (t : ℂ)) n S X = Thermal.evolve t (H p n S) X := by
  rw [conj, Thermal.evolve, neg_mul, neg_smul]

theorem conj_imaginaryEvolve (u : ℝ) (X : Mat n) :
    conj p (-(u : ℂ)) n S X = Thermal.imaginaryEvolve u (H p n S) X := by
  rw [conj, Thermal.imaginaryEvolve, neg_smul, neg_neg]

@[simp] theorem conj_zero (X : Mat n) : conj p 0 n S X = X := by simp [conj]

@[simp] theorem conj_one : conj p z n S 1 = 1 := by
  rw [conj, mul_one, ← Matrix.exp_add_of_commute _ _ (Commute.refl (z • H p n S)).neg_right,
    add_neg_cancel, exp_zero]

theorem conj_add (X Y : Mat n) :
    conj p z n S (X+Y) = conj p z n S X + conj p z n S Y := by
  simp only [conj, mul_add, add_mul]

theorem conj_sub (X Y : Mat n) :
    conj p z n S (X-Y) = conj p z n S X - conj p z n S Y := by
  simp only [conj, mul_sub, sub_mul]

theorem conj_smul (a : ℂ) (X : Mat n) :
    conj p z n S (a • X) = a • conj p z n S X := by
  simp only [conj, mul_smul_comm, smul_mul_assoc]

theorem conj_mul (X Y : Mat n) :
    conj p z n S (X * Y) = conj p z n S X * conj p z n S Y := by
  let E := exp (z • H p n S)
  let F := exp (-(z • H p n S))
  have hFE : F * E = 1 := by
    unfold F E
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (z • H p n S)).neg_left, neg_add_cancel, exp_zero]
  change E * (X * Y) * F = E * X * F * (E * Y * F)
  rw [mul_assoc (E*X) F, mul_assoc E Y F,
    ← mul_assoc F E (Y*F), hFE, one_mul]
  simp only [mul_assoc]

theorem conj_compose (X : Mat n) :
    conj p z n S (conj p w n S X) = conj p (z+w) n S X := by
  have hz : Commute (z • H p n S) (w • H p n S) :=
    ((Commute.refl _).smul_left z).smul_right w
  rw [conj, conj, conj, add_smul, neg_add_rev, Matrix.exp_add_of_commute _ _ hz,
    Matrix.exp_add_of_commute _ _ hz.symm.neg_left.neg_right]
  simp only [mul_assoc]

theorem star_conj (X : Mat n) (hH : star (H p n S) = H p n S) :
    star (conj p z n S X) = conj p (-star z) n S (star X) := by
  simp only [conj, star_mul, star_exp, star_neg, star_smul, hH, neg_smul, neg_neg, mul_assoc]

theorem norm_conj_real (t : ℝ) (X : Mat n) (hH : star (H p n S) = H p n S) :
    ‖conj p (Complex.I * (t : ℂ)) n S X‖ = ‖X‖ := by
  let _ : NormedAlgebra ℚ (Mat n) := .restrictScalars ℚ ℂ _
  let Y := (Complex.I * (t : ℂ)) • H p n S
  have hY : star Y = -Y := by
    simp [Y, star_smul, hH]
  have hp : exp Y ∈ unitary (Mat n) := by
    apply exp_mem_unitary_of_mem_skewAdjoint
    exact hY
  have hm : exp (-Y) ∈ unitary (Mat n) := by
    apply exp_mem_unitary_of_mem_skewAdjoint
    change star (-Y) = -(-Y)
    rw [star_neg, hY]
  rw [conj, CStarRing.norm_mul_mem_unitary _ hm, CStarRing.norm_mem_unitary_mul _ hp]

theorem continuous_conj (X : Mat n) : Continuous (fun u : ℂ => conj p u n S X) := by
  let _ : NormedAlgebra ℚ (Mat n) := .restrictScalars ℚ ℂ _
  have hs : Continuous (fun u : ℂ => u • H p n S) := continuous_id.smul continuous_const
  exact ((exp_continuous.comp hs).mul continuous_const).mul (exp_continuous.comp hs.neg)

variable (X Y : Family)

@[simp] theorem act_zero : act p 0 X = X := by
  funext k
  exact conj_zero p k (box k) _

@[simp] theorem act_one : act p z 1 = 1 := by
  funext k
  exact conj_one p z k (box k)

theorem act_add : act p z (X+Y) = act p z X + act p z Y := by
  funext k
  exact conj_add p z k (box k) _ _

theorem act_sub : act p z (X-Y) = act p z X - act p z Y := by
  funext k
  exact conj_sub p z k (box k) _ _

theorem act_mul : act p z (X*Y) = act p z X * act p z Y := by
  funext k
  exact conj_mul p z k (box k) _ _

theorem act_smul (a : ℂ) : act p z (a • X) = a • act p z X := by
  funext k
  exact conj_smul p z k (box k) _ _

theorem act_compose : act p z (act p w X) = act p (z+w) X := by
  funext k
  exact conj_compose p z w k (box k) _

end Hubbard.Line
