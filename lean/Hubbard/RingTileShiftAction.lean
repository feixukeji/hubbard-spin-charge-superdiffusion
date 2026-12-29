module

public import Hubbard.RingOrigin
public import Hubbard.SectorJensenInvariance

/-!
# Changing the origin of the auxiliary interval matrices

The shift acts only on the physical entries. In the spin-pair sums the
ordering stays that of the interval coordinates; the readout changes the
generators at these coordinates, including when it crosses the seam.
-/

@[expose] public section
noncomputable section
open scoped Fin.CommRing
namespace Hubbard.RingSeries.TileShift
open Fock AuxSplit AuxPhysical AuxTile AuxHermitian AuxRebuild AuxEndpoint AuxEnds AuxConvolution
open Line (ringShift ringShift_annihilator)

variable {L : ℕ} [NeZero L] (a : Fin L)

def block : Mat (Chain.Space L) ≃ₐ[ℂ] Mat (Chain.Space L) :=
  (ringShift a).toAlgEquiv.mapMatrix

theorem block_apply (X : Mat (Chain.Space L)) (i j : Fin 2) :
    block a X i j = ringShift a (X i j) := rfl

theorem block_aux (P : Vec (Chain.Space L)) :
    block a (aux P) = aux (fun b => ringShift a (P b)) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [block_apply, aux, twiceAux]

theorem block_scalar (X : Chain.Space L) : block a (scalar X) = scalar (ringShift a X) := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [block_apply, scalar, h]

theorem block_herm (X : Mat (Chain.Space L)) :
    block a (herm X) = herm (block a X) := by
  have he : block a (reflect X) = reflect (block a X) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [reflect, block_apply, map_star]
  rw [herm, herm, map_smul, map_add, he]

theorem block_T (P Q : Vec (Chain.Space L)) (k : ℕ) :
    block a (T P Q k) = T (fun b => ringShift a (P b)) (fun b => ringShift a (Q b)) k := by
  match k with
  | 0 => exact map_one _
  | 1 => exact block_aux a P
  | 2 => simp only [T, expTwo, map_add, map_smul, map_mul, block_aux]
  | 3 =>
    simp only [T, expThree, logThree, map_sub, map_add, map_smul, map_mul, block_aux,
      block_scalar, Z, V, AuxSplit.comm, dot, map_sum]
    rfl
  | _ + 4 => exact map_zero _

theorem shift_bilinear (x y : Fin L) (b : Fin 3) :
    ringShift a (bilinear annihilator x y b) = bilinear (read annihilator a) x y b := by
  fin_cases b <;> simp [bilinear, Yangian.E, read, map_star]

theorem shift_S (x : Fin L) (b : Fin 3) :
    ringShift a (S annihilator x b) = S (read annihilator a) x b :=
  shift_bilinear a x x b

theorem shift_j (x y : Fin L) (b : Fin 3) :
    ringShift a (j annihilator x y b) = j (read annihilator a) x y b := by
  simp only [j, Pi.smul_apply, Pi.sub_apply, map_smul, map_sub, shift_bilinear]

theorem shift_M (I : Finset (Fin L)) :
    (fun b => ringShift a (M annihilator I b)) = M (read annihilator a) I := by
  funext b
  simp only [M, Finset.sum_apply, map_sum, shift_S]

theorem shift_Y (U : ℝ) (I : Finset (Fin L)) (E : Finset (Fin L × Fin L)) :
    (fun b => ringShift a (Y annihilator U I E b)) = Y (read annihilator a) U I E := by
  funext b
  simp only [Y, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, map_add, map_sum, map_smul, shift_j]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  split <;> simp only [cross, map_sub, map_mul, shift_S, Pi.zero_apply, map_zero]

variable (U μ : ℝ) (B : Finset ℕ)

theorem block_intervalT (l r k : ℕ) :
    block a (intervalT annihilator U B l r k) = intervalT (read annihilator a) U B l r k := by
  rw [intervalT, intervalT, block_T, shift_M, shift_Y]

theorem block_W (l r k : ℕ) :
    block a (W annihilator U B l r k) = W (read annihilator a) U B l r k := by
  induction r using Nat.strong_induction_on generalizing k with
  | ind r ih =>
    by_cases h : l < r
    · rw [W_eq _ _ _ h, W_eq _ _ _ h, map_sub, block_intervalT, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [conv, map_sum, map_mul, ih m (Finset.mem_Ioo.mp hm).2, block_intervalT]
    · rw [W_empty _ _ _ (le_of_not_gt h), W_empty _ _ _ (le_of_not_gt h), map_zero]

theorem block_W' (l r k : ℕ) :
    block a (W' annihilator U B l r k) = W' (read annihilator a) U B l r k := by
  unfold W'
  split
  · rw [block_herm, block_W]
  · exact map_zero _

theorem block_rebuild (l r k : ℕ) :
    block a (rebuild annihilator U B l r k) = rebuild (read annihilator a) U B l r k := by
  induction hn : r-l using Nat.strong_induction_on generalizing l k with
  | ind n ih =>
    by_cases h : l < r
    · rw [rebuild_eq _ _ _ h, rebuild_eq _ _ _ h, map_add, block_W', map_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmn : r-m < n := by have := Finset.mem_Ioo.mp hm; omega
      simp only [conv, map_sum, map_mul, block_W', fun j => ih (r-m) hmn m j rfl]
    · rw [rebuild_empty _ _ _ (le_of_not_gt h), rebuild_empty _ _ _ (le_of_not_gt h)]
      split <;> simp

theorem shift_ham (l r : ℕ) :
    ringShift a (ham annihilator U μ l r) = ham (read annihilator a) U μ l r := by
  simp only [ham, hamiltonian, bond, interaction, charge, spinZ, num, hop, read, map_add, map_sub,
    map_sum, map_smul, map_neg, map_mul, map_star, map_one, ringShift_annihilator]

theorem block_deriv (K : Chain.Space L) (X : Mat (Chain.Space L)) :
    block a (matrixDeriv K X) = matrixDeriv (ringShift a K) (block a X) := by
  apply Matrix.ext
  intro i j
  simp only [block_apply, matrixDeriv_apply, deriv_apply, Ring.lie_def, map_smul, map_sub, map_mul]

theorem block_internal (l r k : ℕ) :
    block a (internal annihilator U μ l r k) = internal (read annihilator a) U μ l r k := by
  rw [internal, internal, block_deriv, shift_ham, block_rebuild]

theorem shift_spinAt (i : ℕ) (b : Fin 3) :
    ringShift a (spinAt annihilator i b) = spinAt (read annihilator a) i b := by
  unfold spinAt
  split
  · exact shift_S a _ b
  · exact map_zero _

theorem shift_currentAt (i : ℕ) (b : Fin 3) :
    ringShift a (currentAt annihilator i b) = currentAt (read annihilator a) i b := by
  unfold currentAt
  split
  · exact shift_j a _ _ b
  · exact map_zero _

theorem block_contact (x y : ℕ) :
    block a (aux (epsComm (spinAt annihilator x) (currentAt annihilator y))) =
      aux (epsComm (spinAt (read annihilator a) x) (currentAt (read annihilator a) y)) := by
  rw [block_aux]
  apply congrArg aux
  funext b
  simp only [epsComm_apply, Ring.lie_def, map_sub, map_mul, shift_spinAt, shift_currentAt]

theorem block_ends (l r k : ℕ) :
    block a (left annihilator U l r k) = left (read annihilator a) U l r k ∧
    block a (right annihilator U l r k) = right (read annihilator a) U l r k := by
  have hs : block a (aux (spinAt annihilator l)) = aux (spinAt (read annihilator a) l) :=
    (block_aux a _).trans (congrArg aux (funext (shift_spinAt a l)))
  rcases k with _ | _ | _ | _ | k <;>
    simp [left, right, apply_ite (block a), block_herm, siteTwo, siteThree, bondLeft, bondRight,
      contactL, contactR, block_contact, hs]

theorem block_delta (l r k : ℕ) : block a (δ l r k) = δ l r k := by
  unfold δ
  split <;> simp

theorem block_residual (l r k : ℕ) :
    block a (residual annihilator U μ l r k) = residual (read annihilator a) U μ l r k := by
  have hp (x y d : ℕ) := (block_ends a U x y d).1
  have hq (x y d : ℕ) := (block_ends a U x y d).2
  simp only [AuxConvolution.residual, corrected, Pi.add_apply, Pi.sub_apply, product, conv,
    map_add, map_sub, map_sum, map_mul, block_delta, block_internal, hp, hq, block_W']

end Hubbard.RingSeries.TileShift
