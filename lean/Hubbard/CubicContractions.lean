module

public import Hubbard.CubicColon

/-!
# The exact contractions for the three cubic sums

The surviving pair of the first derivative is the only current
coefficient. The second derivative sum has no pair contraction even
when the current touches one spin.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic
open Many

variable {p : Model} {i j k x y : ℤ}

def spinTriple (hh : p.h = 0) (i j k : ℤ) :=
  colon₃ (sBlock hh .x i) (sBlock hh .y j) (sBlock hh .y k) -
    colon₃ (sBlock hh .y i) (sBlock hh .x j) (sBlock hh .y k)

def jsTriple (hh : p.h = 0) (k x y : ℤ) :=
  colon₃ (jBlock p .x x) (sBlock hh .y y) (sBlock hh .y k) -
    colon₃ (jBlock p .y x) (sBlock hh .x y) (sBlock hh .y k)

def lastTriple (hh : p.h = 0) (i j x : ℤ) :=
  if i = x ∧ j = x+1 then (exceptional hh x).op
  else colon₃ (sBlock hh .x i) (sBlock hh .y j) (jBlock p .y x) -
    colon₃ (sBlock hh .y i) (sBlock hh .x j) (jBlock p .y x)

theorem spinTriple_eq (hh : p.h = 0) (hij : i < j) (k : ℤ) :
    spinTriple hh i j k = crossSpin i j k -
      (densityPair p .spin (k-j) • spinAxis .x i - densityPair p .spin (k-i) • spinAxis .x j) := by
  have hc (a b : Axis) : Commute (spinAxis a i) (spinAxis .y k) ∨
      Commute (spinAxis b j) (spinAxis .y k) := by
    by_cases he : i = k
    · exact Or.inr (spin_comm (by omega) _ _)
    · exact Or.inl (spin_comm he _ _)
  rw [spinTriple,colon_three_touch (sBlock hh .x i) (sBlock hh .y j) (sBlock hh .y k)
        (spin_comm hij.ne .x .y) (hc .x .y)
        (state_three_odd hh (half_spin_x i) (half_spin_y j) (half_spin_y k)),
    colon_three_touch (sBlock hh .y i) (sBlock hh .x j) (sBlock hh .y k)
        (spin_comm hij.ne .y .x) (hc .y .x)
        (state_three_odd hh (half_spin_y i) (half_spin_x j) (half_spin_y k)),
    crossSpin,COp_eq_axis,jordan_sub]
  simp only [sBlock,spin_jordan hh,ite_true,reduceCtorEq,ite_false,zero_smul,
    zero_add,add_zero]
  abel

theorem jsTriple_eq (hh : p.h = 0) (hy : y ≠ x) (hy' : y ≠ x+1) (k : ℤ) :
    jsTriple hh k x y = jsSpin k x y - densityPair p .spin (k-y) • currentAxis .x x := by
  have hc (a b : Axis) : Commute (currentAxis a x) (spinAxis .y k) ∨
      Commute (spinAxis b y) (spinAxis .y k) := by
    by_cases he : y = k
    · exact Or.inl (current_spin_comm (by omega) (by omega) _ _)
    · exact Or.inr (spin_comm he _ _)
  rw [jsTriple,colon_three_touch (jBlock p .x x) (sBlock hh .y y) (sBlock hh .y k)
        (current_spin_comm hy hy' .x .y) (hc .x .y)
        (state_three_odd hh (half_current_x x) (half_spin_y y) (half_spin_y k)),
    colon_three_touch (jBlock p .y x) (sBlock hh .x y) (sBlock hh .y k)
        (current_spin_comm hy hy' .y .x) (hc .y .x)
        (state_three_odd hh (half_current_y x) (half_spin_x y) (half_spin_y k)),
    jsSpin,JSOp_eq_axis,jordan_sub]
  simp only [sBlock,jBlock,spin_jordan hh,state_jordan_currentAxis_spinAxis p hh,
    ite_true,reduceCtorEq,ite_false,zero_smul,zero_add,add_zero,sub_zero]
  abel

theorem state_reverse_jordan (hh : p.h = 0) (a b : Axis) (i x : ℤ) :
    state p (jordan (spinAxis a i) (currentAxis b x)) = 0 := by
  rw [jordan_comm,state_jordan_currentAxis_spinAxis p hh]

theorem lastTriple_eq (hh : p.h = 0) (hij : i < j) (x : ℤ) :
    lastTriple hh i j x = crossCurrent i j x := by
  unfold lastTriple
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  · rename_i h
    have hc (a b : Axis) : Commute (spinAxis a i) (currentAxis .y x) ∨
        Commute (spinAxis b j) (currentAxis .y x) := by
      by_cases he : i = x ∨ i = x+1
      · exact Or.inr (current_spin_comm (by omega) (by omega) _ _).symm
      · exact Or.inl (current_spin_comm (by omega) (by omega) _ _).symm
    rw [colon_three_touch (sBlock hh .x i) (sBlock hh .y j) (jBlock p .y x)
        (spin_comm hij.ne .x .y) (hc .x .y)
        (state_three_odd hh (half_spin_x i) (half_spin_y j) (half_current_y x)),
      colon_three_touch (sBlock hh .y i) (sBlock hh .x j) (jBlock p .y x)
        (spin_comm hij.ne .y .x) (hc .y .x)
        (state_three_odd hh (half_spin_y i) (half_spin_x j) (half_current_y x)),
      crossCurrent,COp_eq_axis,jordan_sub]
    simp only [sBlock,jBlock,spin_jordan hh,state_reverse_jordan hh,
      reduceCtorEq,ite_false,zero_smul,zero_add,sub_zero]

end Hubbard.Line.Cubic
