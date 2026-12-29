module

public import Hubbard.AuxReversalPhysical

/-!
# Time reversal in the real auxiliary basis

The index exchange with signs compensates complex conjugation of the
Pauli basis. The resulting action is multiplicative, including for factors
with overlapping physical support.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxReversal
open Fock AuxSplit AuxPhysical AuxHermitian AuxEnds AuxEndpoint

abbrev Block (L : ℕ) := Mat (Chain.Space L)
variable {L : ℕ}

def theta : Block L →+* Block L where
  toFun X := !![time (X 1 1), -time (X 1 0); -time (X 0 1), time (X 0 0)]
  map_zero' := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_one' := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' X Y := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_mul' X Y := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> abel

theorem theta_apply (X : Block L) :
    theta X = !![time (X 1 1), -time (X 1 0); -time (X 0 1), time (X 0 0)] := rfl

theorem theta_smul (z : ℂ) (X : Block L) : theta (z • X) = star z • theta X := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [theta_apply, time_smul]

theorem theta_reflect (X : Block L) : theta (reflect X) = reflect (theta X) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [theta_apply, reflect, time_star]

theorem theta_herm (X : Block L) : theta (herm X) = herm (theta X) := by
  simp [herm, theta_smul, theta_reflect]

theorem theta_scalar (x : Chain.Space L) : theta (scalar x) = scalar (time x) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [theta_apply, scalar]

theorem theta_aux (P : Vec (Chain.Space L)) :
    theta (aux P) = aux (fun a => time (P a)) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [theta_apply, aux, twiceAux, time_smul, Complex.conj_I] <;> module

theorem theta_deriv {K : Chain.Space L} (hk : time K = K) (X : Block L) :
    theta (matrixDeriv K X) = -matrixDeriv K (theta X) := by
  have hd (x : Chain.Space L) : time (AuxEnds.deriv K x) = -AuxEnds.deriv K (time x) := by
    rw [deriv_apply, deriv_apply, Ring.lie_def, Ring.lie_def, time_smul, map_sub, map_mul,
      map_mul, hk, Complex.star_def, Complex.conj_I, neg_smul]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [theta_apply, matrixDeriv_apply, hd]

theorem time_M (I : Finset (Fin L)) (a : Fin 3) :
    time (M annihilator I a) = -M annihilator I a := by
  simp only [M, Finset.sum_apply, map_sum, time_spin, Finset.sum_neg_distrib]

theorem time_Y (U : ℝ) (I : Finset (Fin L)) (B : Finset (Fin L × Fin L)) (a : Fin 3) :
    time (Y annihilator U I B a) = Y annihilator U I B a := by
  simp only [Y, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, map_add, map_sum, time_smul,
    time_current, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split <;> simp [cross, time_spin]

variable {P Q : Vec (Chain.Space L)}

theorem theta_logThree (hp : ∀ a, time (P a) = -P a) (hq : ∀ a, time (Q a) = Q a) :
    theta (logThree P Q) = -logThree P Q := by
  have hz : (fun a => time (Z Q a)) = -Z Q := by
    funext a
    simp [Z, AuxSplit.comm, time_smul, hq, Complex.conj_I]
  have hv : (fun a => time (V P a)) = -V P := by
    funext a
    simp only [Pi.neg_apply, V, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [time_smul, hp]
    module
  have hd : time (dot P P) = dot P P := by simp [dot, hp]
  simp only [logThree, map_sub, theta_smul, theta_aux, theta_scalar, hz, hv, hd, map_neg]
  simp [Complex.conj_I]
  module

theorem theta_T (hp : ∀ a, time (P a) = -P a) (hq : ∀ a, time (Q a) = Q a) (k : ℕ) :
    theta (T P Q k) = (-1 : ℂ)^k • T P Q k := by
  have hP : theta (aux P) = -aux P := by
    rw [theta_aux, show (fun a => time (P a)) = -P from funext hp, map_neg]
  have hQ : theta (aux Q) = aux Q := by rw [theta_aux, funext hq]
  match k with
  | 0 => simp [T]
  | 1 => simp [T, hP]
  | 2 => simp [T, expTwo, theta_smul, hP, hQ]
  | 3 =>
    simp [T, expThree, theta_smul, theta_logThree hp hq, hP, hQ, pow_succ]
  | _ + 4 => simp [T]

theorem time_spinAt (i : ℕ) (a : Fin 3) :
    time (spinAt (L := L) annihilator i a) = -spinAt annihilator i a := by
  unfold spinAt
  split <;> simp [time_spin]

theorem time_currentAt (i : ℕ) (a : Fin 3) :
    time (currentAt (L := L) annihilator i a) = currentAt annihilator i a := by
  unfold currentAt
  split <;> simp [time_current]

theorem theta_aux_spinAt (i : ℕ) :
    theta (aux (spinAt (L := L) annihilator i)) = -aux (spinAt annihilator i) := by
  rw [theta_aux, ← map_neg]
  exact congrArg aux (funext (time_spinAt i))

theorem theta_contact (i j : ℕ) :
    theta (aux (epsComm (spinAt (L := L) annihilator i) (currentAt annihilator j))) =
      -aux (epsComm (spinAt annihilator i) (currentAt annihilator j)) := by
  rw [theta_aux, ← map_neg]
  apply congrArg aux
  funext a
  simp only [Pi.neg_apply, epsComm_apply, Ring.lie_def, map_sub, map_mul, time_spinAt,
    time_currentAt, neg_mul, mul_neg]
  abel

end Hubbard.AuxReversal
