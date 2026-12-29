module

public import Hubbard.LineTransverse
public import Hubbard.YangianEdgeSpin

/-!
# The three Cartesian spin and current components on the line

The transverse components use the same ladder bilinears as the
Yangian identities. The third components are the physical observables
already used by the continuity equation and conductivity.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open CARTrace Yangian Spin

inductive Axis where
  | x | y | z
  deriving DecidableEq

def spinAxis (a : Axis) (x : ℤ) : ChainAlg :=
  match a with
  | .x => (1/2 : ℂ) • (S annihilate x up + S annihilate x down)
  | .y => (-Complex.I/2) • (S annihilate x up - S annihilate x down)
  | .z => densityOp .spin x

def currentAxis (a : Axis) (x : ℤ) : ChainAlg :=
  match a with
  | .x => (1/2 : ℂ) • (J annihilate x (x+1) up + J annihilate x (x+1) down)
  | .y => (-Complex.I/2) • (J annihilate x (x+1) up - J annihilate x (x+1) down)
  | .z => currentOp .spin x

variable (p : Model) (a : Axis) (x : ℤ)

@[simp] theorem spinAxis_z : spinAxis .z x = densityOp .spin x := rfl
@[simp] theorem currentAxis_z : currentAxis .z x = currentOp .spin x := rfl

theorem spinAxis_even : spinAxis a x ∈ evenAlg annihilate (around x 1) := by
  cases a
  · exact (evenAlg _ _).smul_mem (add_mem (S_even x up) (S_even x down)) _
  · exact (evenAlg _ _).smul_mem (sub_mem (S_even x up) (S_even x down)) _
  · exact densityOp_even_around .spin x

theorem currentAxis_even : currentAxis a x ∈ evenAlg annihilate (around x 1) := by
  cases a
  · exact (evenAlg _ _).smul_mem (add_mem (J_even x up) (J_even x down)) _
  · exact (evenAlg _ _).smul_mem (sub_mem (J_even x up) (J_even x down)) _
  · exact currentOp_even_around .spin x

theorem state_spinAxis (hh : p.h = 0) : state p (spinAxis a x) = 0 := by
  cases a <;> simp [spinAxis, state_spin_zero p hh]

@[simp] theorem state_currentAxis : state p (currentAxis a x) = 0 := by
  cases a <;> simp [currentAxis]

@[simp] theorem translate_spinAxis (y : ℤ) : translate y (spinAxis a x) = spinAxis a (x+y) := by
  cases a <;> simp [spinAxis]

@[simp] theorem translate_currentAxis (y : ℤ) :
    translate y (currentAxis a x) = currentAxis a (x+y) := by
  cases a <;> simp [currentAxis, show x+1+y = x+y+1 by omega]

theorem norm_spinAxis_le : ‖spinAxis a x‖ ≤ 2 := by
  cases a
  · rw [spinAxis,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    have h := (norm_add_le _ _).trans (add_le_add (norm_S_le x up) (norm_S_le x down))
    linarith
  · rw [spinAxis,norm_smul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
    have h := (norm_sub_le _ _).trans (add_le_add (norm_S_le x up) (norm_S_le x down))
    linarith
  · exact norm_densityOp .spin x

theorem norm_currentAxis_le : ‖currentAxis a x‖ ≤ 2 := by
  cases a
  · rw [currentAxis,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    have h := (norm_add_le _ _).trans
      (add_le_add (norm_J_le x (x+1) up) (norm_J_le x (x+1) down))
    linarith
  · rw [currentAxis,norm_smul,norm_div,norm_neg,Complex.norm_I,Complex.norm_ofNat]
    have h := (norm_sub_le _ _).trans
      (add_le_add (norm_J_le x (x+1) up) (norm_J_le x (x+1) down))
    linarith
  · exact norm_currentOp .spin x

theorem star_ladder_spin (s : Spin) :
    star (S annihilate x s) = S annihilate x (opp s) := by simp [S,E]

theorem star_ladder_current (s : Spin) :
    star (J annihilate x (x+1) s) = J annihilate x (x+1) (opp s) := by
  simp only [J,E,star_smul,star_sub,star_mul,star_star,opp_opp,star_neg,
    Complex.star_def, Complex.conj_I,neg_neg]
  rw [neg_smul,← smul_neg,neg_sub]

@[simp] theorem star_spinAxis : star (spinAxis a x) = spinAxis a x := by
  cases a
  · simp [spinAxis,star_smul,star_ladder_spin,opp,add_comm]
  · simp [spinAxis,star_smul,star_ladder_spin,opp]
    module
  · exact star_densityOp _ _

@[simp] theorem star_currentAxis : star (currentAxis a x) = currentAxis a x := by
  cases a
  · simp [currentAxis,star_smul,star_ladder_current,opp,add_comm]
  · simp [currentAxis,star_smul,star_ladder_current,opp]
    module
  · exact star_currentOp _ _

end Hubbard.Line
