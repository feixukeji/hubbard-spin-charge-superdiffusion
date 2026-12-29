module

public import Hubbard.AuxPhysical
public import Hubbard.YangianOpen

/-!
# Open-chain derivatives of the three spin and Yangian components

The longitudinal component is the uncut Yangian of `Yangian.dy_uncut`.
The two transverse identities follow by commuting it with the conserved
total spin. The physical algebra can be any CAR representation.
-/

@[expose] public section
noncomputable section

namespace Hubbard.AuxEnds
open AuxSplit AuxPhysical Spin
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℂ A]

def deriv (H : A) : A →ₗ[ℂ] A where
  toFun X := Complex.I • ⁅H,X⁆
  map_add' _ _ := by rw [lie_add, smul_add]
  map_smul' r X := by rw [lie_smul, smul_comm]; rfl

theorem deriv_apply (H X : A) : deriv H X = Complex.I • ⁅H,X⁆ := rfl

theorem deriv_mul (H X W : A) : deriv H (X * W) = deriv H X * W + X * deriv H W := by
  simp only [deriv_apply, Yangian.lie_product, smul_add, smul_mul_assoc, mul_smul_comm]

theorem deriv_lie (H X W : A) : deriv H ⁅X,W⁆ = ⁅deriv H X,W⁆ + ⁅X,deriv H W⁆ := by
  simp only [Ring.lie_def, map_sub, deriv_mul]
  abel

def dv (H : A) (X : Vec A) : Vec A := fun a => deriv H (X a)

variable [StarRing A] {L : ℕ} (c : Fin (L+1) → Spin → A)

def H (U μ : ℝ) := hamiltonian c Finset.univ (Chain.openBonds (L+1)) U μ 0
def total := M c Finset.univ
def openY (U : ℝ) := Y c U Finset.univ (Chain.openBonds (L+1))

theorem cross_z (x y : Fin (L+1)) :
    cross (S c x) (S c y) 2 = Yangian.C3 c x y := by
  simp [cross, nextAxis, prevAxis, S, bilinear, Yangian.C3, Yangian.cross, Yangian.S,
    Yangian.opp, mul_add, add_mul, sub_mul, mul_sub]
  module

theorem openY_z (U : ℝ) : openY c U 2 = Yangian.Y c (fun _ => 1) U := by
  have hp (x y : Fin (L+1)) :
      (if x < y then cross (S c x) (S c y) else (0 : Vec A)) 2 =
        Yangian.radial (fun _ => 1) x y • Yangian.C3 c x y := by
    by_cases h : x < y
    · simp [h, Yangian.radial, show x.val < y.val from h, cross_z]
    · simp [h, Yangian.radial, show ¬x.val < y.val from h]
  simp only [openY, Y, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, hp, j_z, Yangian.Y,
    Yangian.bilocal, one_div, Finset.smul_sum]

variable {c}

private lemma ladder_conserved (hc : CAR c) (U μ : ℝ) (s : Spin) :
    deriv (H c U μ) (∑ z, Yangian.S c z s) = 0 := by
  rw [map_sum]
  simp_rw [deriv_apply, H, Yangian.transverse_continuity hc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  simp [Yangian.edgeJ, Finset.sum_sub_distrib]

/-- Conservation of all three components at zero magnetic field. -/
theorem DM (hc : CAR c) (U μ : ℝ) (a : Fin 3) : deriv (H c U μ) (total c a) = 0 := by
  rw [total, M, Finset.sum_apply]
  fin_cases a
  · change deriv _ (∑ z, (1/2 : ℂ) • (Yangian.S c z up + Yangian.S c z down)) = 0
    rw [← Finset.smul_sum, Finset.sum_add_distrib, map_smul, map_add,
      ladder_conserved hc, ladder_conserved hc, add_zero, smul_zero]
  · change deriv _ (∑ z, (-Complex.I/2) • (Yangian.S c z up - Yangian.S c z down)) = 0
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, map_smul, map_sub,
      ladder_conserved hc, ladder_conserved hc, sub_self, smul_zero]
  · exact hc.total_conservation .spin (Chain.openBonds (L+1)) U μ 0

private theorem DY_z (hc : CAR c) {U : ℝ} (hU : U ≠ 0) (μ : ℝ) :
    deriv (H c U μ) (openY c U 2) =
      (2 / (U : ℂ)) • (S c 0 2 - S c (Fin.last L) 2) := by
  rw [openY_z]
  exact Yangian.dy_uncut hc hU μ

/-- Apply a total-spin commutator to the known longitudinal identity. -/
private theorem DY_rotate (hc : CAR c) {U : ℝ} (hU : U ≠ 0) (μ : ℝ) (a : Fin 3) :
    deriv (H c U μ) (AuxSplit.comm (total c a) (openY c U 2)) =
      (2 / (U : ℂ)) • (AuxSplit.comm (total c a) (S c 0 2) -
        AuxSplit.comm (total c a) (S c (Fin.last L) 2)) := by
  change deriv _ ⁅total c a,openY c U 2⁆ =
    (2 / (U : ℂ)) • (⁅total c a,S c 0 2⁆ - ⁅total c a,S c (Fin.last L) 2⁆)
  rw [deriv_lie, DM hc, zero_lie, zero_add, DY_z hc hU, lie_smul, lie_sub]

theorem DY (hc : CAR c) {U : ℝ} (hU : U ≠ 0) (μ : ℝ) :
    dv (H c U μ) (openY c U) = (2 / (U : ℂ)) • (S c 0 - S c (Fin.last L)) := by
  have hy : Rotates (total c) (openY c U) :=
    M_rotates_Y hc U fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hs (x : Fin (L+1)) : Rotates (total c) (S c x) :=
    M_rotates_bilinear hc (Finset.mem_univ x) (Finset.mem_univ x)
  have step (a : Fin 3) := DY_rotate hc hU μ a
  simp_rw [hy _ _, hs 0 _ _, hs (Fin.last L) _ _, map_smul, ← smul_sub,
    smul_comm (2 / (U : ℂ)) Complex.I] at step
  have cancel (a : Fin 3) := congrArg (fun x : A => Complex.I⁻¹ • x) (step a)
  simp only [inv_smul_smul₀ Complex.I_ne_zero] at cancel
  funext b
  simp only [dv, Pi.smul_apply, Pi.sub_apply]
  fin_cases b
  · exact cancel 1
  · have e := cancel 0
    change deriv _ (-(openY c U 1)) = (2 / (U : ℂ)) • (-S c 0 1 - -S c (Fin.last L) 1) at e
    rw [map_neg, neg_sub_neg, ← neg_sub, smul_neg, neg_inj] at e
    exact e
  · exact DY_z hc hU μ

end Hubbard.AuxEnds
