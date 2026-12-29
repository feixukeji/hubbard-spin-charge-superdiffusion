module

public import Hubbard.CubicReplacement
public import Hubbard.LineRotationCovariant

/-!
# Ordinary pair blocks in the many-factor estimate

The row sum of a normalised spin pair is exactly one. The current has
a uniform finite absolute row sum, independently of its position.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Many

def oldSpin (p : Model) (a : Axis) (x : ℤ) := Cubic.oldScale p • spinAxis a x

theorem oldSpin_pair (p : Model) (hf : p.h = 0) (a : Axis) (x y : ℤ) :
    ‖state p (star (oldSpin p a x) * oldSpin p a y)‖ =
      ‖Cubic.oldScale p‖ ^ 2 * ‖densityPair p .spin (y-x)‖ := by
  rw [oldSpin,oldSpin,star_smul,star_spinAxis,smul_mul_assoc,mul_smul_comm,
    map_smul,map_smul,state_spinAxis_mul_spinAxis p hf,ite_eq_left rfl,
    ← densityPair_sub,chainCov,state_spin_zero p hf,zero_mul,sub_zero,
    norm_smul,norm_smul,norm_star,sq,mul_assoc]

theorem oldSpin_full (p : Model) (hf : p.h = 0) (a : Axis) (x : ℤ) :
    HasSum (fun y => ‖state p (star (oldSpin p a x) * oldSpin p a y)‖) 1 := by
  rw [← (Equiv.addRight x).hasSum_iff]
  have h := ((Cubic.summable_cov p).norm.mul_left (‖Cubic.oldScale p‖ ^ 2)).hasSum
  rw [Cubic.oldScale_normalized] at h
  simpa only [Function.comp_def,Equiv.coe_addRight,oldSpin_pair p hf,add_sub_cancel_right] using h

theorem sum_oldSpin (p : Model) (hf : p.h = 0) (a : Axis) (x : ℤ) (s : Finset ℤ) :
    (∑ y ∈ s, ‖state p (star (oldSpin p a x) * oldSpin p a y)‖) ≤ 1 := by
  have h := oldSpin_full p hf a x
  exact (h.summable.sum_le_tsum s (fun _ _ => norm_nonneg _)).trans_eq h.tsum_eq

def currentMass (p : Model) (a : Axis) :=
  ∑' r, ‖pairAt p (currentAxis a 0) (currentAxis a 0) r‖

def currentCost (p : Model) :=
  1 + currentMass p .x + currentMass p .y + currentMass p .z

theorem currentMass_nonneg (p : Model) (a : Axis) : 0 ≤ currentMass p a :=
  tsum_nonneg (fun _ => norm_nonneg _)

theorem one_le_currentCost (p : Model) : 1 ≤ currentCost p := by
  unfold currentCost
  linarith [currentMass_nonneg p .x,currentMass_nonneg p .y,currentMass_nonneg p .z]

theorem currentMass_le (p : Model) (a : Axis) : currentMass p a ≤ currentCost p := by
  unfold currentCost
  cases a <;>
    linarith [currentMass_nonneg p .x,currentMass_nonneg p .y,currentMass_nonneg p .z]

theorem currentAxis_full (p : Model) (a : Axis) (x : ℤ) :
    HasSum (fun y => ‖state p (star (currentAxis a x) * currentAxis a y)‖)
      (currentMass p a) := by
  rw [← (Equiv.addRight x).hasSum_iff]
  have ha := currentAxis_mem p a 0
  refine (summable_pairAt p ha ha).norm.hasSum.congr_fun fun y => ?_
  change ‖state p (star (currentAxis a x) * currentAxis a (y+x))‖ = _
  rw [pairAt,star_currentAxis,star_currentAxis,chainCov,state_currentAxis,
    zero_mul,sub_zero,translate_currentAxis,zero_add,← state_translate p x
      (currentAxis a 0 * currentAxis a y),map_mul (translate x),translate_currentAxis,translate_currentAxis,
    zero_add]

theorem sum_currentAxis (p : Model) (a : Axis) (x : ℤ) (s : Finset ℤ) :
    (∑ y ∈ s, ‖state p (star (currentAxis a x) * currentAxis a y)‖) ≤ currentCost p := by
  have h := currentAxis_full p a x
  exact ((h.summable.sum_le_tsum s (fun _ _ => norm_nonneg _)).trans_eq h.tsum_eq).trans
    (currentMass_le p a)

end Hubbard.Line.Many
