module

public import Hubbard.CubicLocal
public import Hubbard.ManyColon

/-!
# Colon products for the Section 5 operators

The third factor can overlap either of the first two supports. If it
overlaps both, the term is retained as a single centred local block.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open CARTrace Many

variable {p : Model} {A B C : ChainAlg} {w : ℕ} {M : ℝ}

def symThree (A B C : ChainAlg) := (1/6:ℂ) •
  (A*(B*C)+A*(C*B)+B*(A*C)+B*(C*A)+C*(A*B)+C*(B*A))

theorem symThree_left (hab : Commute A B) (hac : Commute A C) :
    symThree A B C = jordan (A*B) C := by
  have he : B*(A*C) = A*(B*C) := by rw [← mul_assoc,← hab.eq,mul_assoc]
  have he' : B*(C*A) = A*(B*C) := by rw [← hac.eq,he]
  have he'' : C*(A*B) = A*(C*B) := by rw [← mul_assoc,← hac.eq,mul_assoc]
  rw [symThree,jordan,← hab.eq,he,he',he'',mul_assoc]
  module

theorem symThree_touch (hab : Commute A B) (hc : Commute A C ∨ Commute B C) :
    symThree A B C = jordan (A*B) C := by
  rcases hc with h | h
  · exact symThree_left hab h
  have he : symThree A B C = symThree B A C := by
    unfold symThree
    congr 1
    abel
  rw [he,symThree_left hab.symm h,hab.eq]

theorem colon_two_eq (a b : Block p w M) :
    colon₂ a b = jordan a.op b.op - state p (jordan a.op b.op) • (1:ChainAlg) := by
  simp only [colon₂,raw₂,jordan,map_smul,map_add,smul_eq_mul,add_smul,mul_smul]
  module

theorem colon_three_eq (a b c : Block p w M) :
    colon₃ a b c = symThree a.op b.op c.op -
      state p (symThree a.op b.op c.op) • (1:ChainAlg) -
      (state p (jordan a.op b.op) • c.op + state p (jordan b.op c.op) • a.op +
        state p (jordan a.op c.op) • b.op) := by
  simp only [colon₃,raw₃,symThree,jordan,map_smul,map_add,smul_eq_mul,add_smul,mul_smul]
  module

theorem colon_three_touch (a b c : Block p w M) (hab : Commute a.op b.op)
    (hc : Commute a.op c.op ∨ Commute b.op c.op)
    (h : state p (jordan (a.op*b.op) c.op) = 0) :
    colon₃ a b c = jordan (a.op*b.op) c.op -
      (state p (jordan a.op b.op) • c.op + state p (jordan b.op c.op) • a.op +
        state p (jordan a.op c.op) • b.op) := by
  rw [colon_three_eq,symThree_touch hab hc,h,zero_smul,sub_zero]

theorem state_three_odd (hh : p.h = 0) (ha : halfTurn A = -A)
    (hb : halfTurn B = -B) (hc : halfTurn C = -C) :
    state p (jordan (A*B) C) = 0 :=
  state_even_odd hh (by rw [map_mul halfTurn,ha,hb,neg_mul_neg]) hc

def sBlock (hh : p.h = 0) (a : Axis) (i : ℤ) : Block p 2 16 where
  c := i
  op := spinAxis a i
  local_even := evenAlg_mono (by
    intro j hj
    simp only [around,Set.mem_Icc] at *
    omega) (spinAxis_even a i)
  centred := state_spinAxis p a i hh
  bound := (norm_spinAxis_le _ _).trans (by norm_num)

def jBlock (p : Model) (a : Axis) (i : ℤ) : Block p 2 16 where
  c := i
  op := currentAxis a i
  local_even := evenAlg_mono (by
    intro j hj
    simp only [around,Set.mem_Icc] at *
    omega) (currentAxis_even a i)
  centred := state_currentAxis p a i
  bound := (norm_currentAxis_le _ _).trans (by norm_num)

def kBlock (hh : p.h = 0) (i : ℤ) : Block p 2 16 where
  c := i
  op := KOp i
  local_even := KOp_even i
  centred := state_KOp hh i
  bound := (norm_KOp_le _).trans (by norm_num)

theorem norm_jordan (A B : ChainAlg) : ‖jordan A B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [jordan,norm_smul,norm_div,norm_one,Complex.norm_ofNat]
  linarith [norm_add_le_of_le (norm_mul_le A B) (norm_mul_le B A)]

theorem jordan_even {T : Set ℤ} (ha : A ∈ evenAlg annihilate T) (hb : B ∈ evenAlg annihilate T) :
    jordan A B ∈ evenAlg annihilate T :=
  (evenAlg _ _).smul_mem (add_mem (mul_mem ha hb) (mul_mem hb ha)) _

/-- The exceptional adjacent pair is a single centred local factor. -/
def exceptional (hh : p.h = 0) (x : ℤ) : Block p 2 16 where
  c := x
  op := crossCurrent x (x+1) x
  local_even := by
    have h (a : Axis) : spinAxis a x ∈ evenAlg annihilate (around x 2) :=
      evenAlg_mono (by simp [around]) (spin_single a x)
    have h' (a : Axis) : spinAxis a (x+1) ∈ evenAlg annihilate (around x 2) :=
      evenAlg_mono (by simp only [Set.singleton_subset_iff,around,Set.mem_Icc]; omega)
        (spin_single a (x+1))
    have hj : currentAxis .y x ∈ evenAlg annihilate (around x 2) :=
      evenAlg_mono (by intro i hi; simp only [around,Set.mem_Icc] at *; omega)
        (currentAxis_even .y x)
    rw [crossCurrent,COp_eq_axis]
    exact jordan_even (sub_mem (mul_mem (h _) (h' _)) (mul_mem (h _) (h' _))) hj
  centred := state_crossCurrent hh _ _ _
  bound := by
    have h : ‖COp x (x+1)‖ ≤ 8 := by
      rw [COp_eq_axis]
      exact (norm_sub_le_of_le
        (norm_mul_le_of_le (norm_spinAxis_le _ _) (norm_spinAxis_le _ _))
        (norm_mul_le_of_le (norm_spinAxis_le _ _) (norm_spinAxis_le _ _))).trans_eq
          (by norm_num)
    exact (norm_jordan _ _).trans ((mul_le_mul h (norm_currentAxis_le _ _) (norm_nonneg _)
      (by norm_num)).trans_eq (by norm_num))

theorem jSpin_colon (hh : p.h = 0) (x k : ℤ) :
    jSpin x k = colon₂ (jBlock p .z x) (sBlock hh .y k) := by
  rw [colon_two_eq]
  change jSpin x k = jSpin x k - state p (jSpin x k) • (1:ChainAlg)
  rw [state_jSpin hh,zero_smul,sub_zero]

theorem kSpin_colon (hh : p.h = 0) (k x : ℤ) :
    kSpin k x = colon₂ (kBlock hh x) (sBlock hh .y k) := by
  rw [colon_two_eq]
  change kSpin k x = kSpin k x - state p (kSpin k x) • (1:ChainAlg)
  rw [state_kSpin hh,zero_smul,sub_zero]

theorem jCurrent_colon (hh : p.h = 0) (x k : ℤ) :
    jCurrent x k = colon₂ (jBlock p .z x) (jBlock p .y k) := by
  rw [colon_two_eq]
  change jCurrent x k = jCurrent x k - state p (jCurrent x k) • (1:ChainAlg)
  rw [state_jCurrent hh,zero_smul,sub_zero]

end Hubbard.Line.Cubic
