module

public import Hubbard.CubicRoot
public import Hubbard.LineRotationTranspose

/-!
# Support, parity and contractions of the local cubic factors
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic
open CARTrace Yangian Rotation Spin

variable {p : Model} {i j k x y : ℤ} {A B : ChainAlg}

theorem bilinear_even {T : Set ℤ} (hi : i ∈ T) (hj : j ∈ T) (a : Axis) :
    axisBilinear a i j ∈ evenAlg annihilate T := by
  cases a
  · exact (evenAlg _ _).smul_mem (add_mem (E_even hi hj up down) (E_even hi hj down up)) _
  · exact (evenAlg _ _).smul_mem (sub_mem (E_even hi hj up down) (E_even hi hj down up)) _
  · exact (evenAlg _ _).smul_mem (sub_mem (hop_even hi hj up) (hop_even hi hj down)) _

theorem spin_single (a : Axis) (i : ℤ) :
    spinAxis a i ∈ evenAlg annihilate {i} := by
  rw [spinAxis_eq_bilinear]
  exact bilinear_even (by simp) (by simp) _

theorem current_bond (a : Axis) (i : ℤ) :
    currentAxis a i ∈ evenAlg annihilate {i,i+1} := by
  rw [currentAxis_eq_bilinear]
  exact (evenAlg _ _).smul_mem (sub_mem (bilinear_even (by simp) (by simp) _)
    (bilinear_even (by simp) (by simp) _)) _

theorem spin_comm (hij : i ≠ j) (a b : Axis) : Commute (spinAxis a i) (spinAxis b j) :=
  even_comm car_line (by simpa using hij) (spin_single _ _) (evenAlg_le (spin_single _ _))

theorem current_spin_comm (hi : y ≠ x) (hi' : y ≠ x+1) (a b : Axis) :
    Commute (currentAxis a x) (spinAxis b y) :=
  even_comm car_line (by simp [hi,hi'])
    (current_bond _ _) (evenAlg_le (spin_single _ _))

theorem jordan_comm (A B : ChainAlg) : jordan A B = jordan B A := by
  rw [jordan,jordan,add_comm]

theorem jordan_of_commute (h : Commute A B) : jordan A B = A*B := by
  rw [jordan,← h.eq]
  module

theorem spin_jordan (hh : p.h = 0) (a b : Axis) (i j : ℤ) :
    state p (jordan (spinAxis a i) (spinAxis b j)) =
      if a = b then densityPair p .spin (j-i) else 0 := by
  by_cases h : a = b
  · subst b
    have hc : Commute (spinAxis a i) (spinAxis a j) := by
      by_cases he : i = j
      · subst j; exact Commute.refl _
      · exact spin_comm he _ _
    rw [jordan_of_commute hc,state_spinAxis_mul_spinAxis p hh,ite_eq_left rfl,
      ite_eq_left rfl,← densityPair_sub,chainCov,state_spin_zero p hh,
      zero_mul,sub_zero]
  · rw [jordan,map_smul,map_add,state_spinAxis_mul_spinAxis p hh,
      state_spinAxis_mul_spinAxis p hh,ite_eq_right h,ite_eq_right (Ne.symm h),
      ite_eq_right h,add_zero,smul_zero]

theorem KOp_axis (x : ℤ) :
    KOp x = axisBilinear .z x (x+2) + axisBilinear .z (x+2) x -
      (2:ℂ) • spinAxis .z (x+1) := by
  have h (i j : ℤ) : axisBilinear .z i j =
      (1/2:ℂ) • (E annihilate i up j up - E annihilate i down j down) := rfl
  rw [h,h,← EAt_eq,← EAt_eq,← EAt_eq,← EAt_eq,
    ← ofQuasi_sub,← ofQuasi_sub,← ofQuasi_smul,← ofQuasi_smul,
    ← ofQuasi_add,← spinAxisAt_eq,← ofQuasi_smul,← ofQuasi_sub]
  rfl

theorem KOp_even (x : ℤ) : KOp x ∈ evenAlg annihilate (around x 2) := by
  have h : x ∈ around x 2 := by simp only [around,Set.mem_Icc]; omega
  have h' : x+2 ∈ around x 2 := by simp only [around,Set.mem_Icc]; omega
  have h'' : around (x+1) 1 ⊆ around x 2 := by
    intro i hi
    simp only [around,Set.mem_Icc] at *
    omega
  rw [KOp_axis]
  exact sub_mem (add_mem (bilinear_even h h' _) (bilinear_even h' h _))
    ((evenAlg _ _).smul_mem (evenAlg_mono h'' (spinAxis_even _ _)) _)

theorem norm_KOp_le (x : ℤ) : ‖KOp x‖ ≤ 6 := by
  have h (i j : ℤ) : ‖axisBilinear .z i j‖ ≤ 1 := by
    change ‖(1/2:ℂ) • (E annihilate i up j up - E annihilate i down j down)‖ ≤ 1
    rw [norm_smul,norm_div,norm_one,Complex.norm_ofNat]
    have h₁ := norm_sub_le_of_le (norm_E_le i j up up) (norm_E_le i j down down)
    linarith
  rw [KOp_axis]
  have h₂ : ‖(2:ℂ) • spinAxis .z (x+1)‖ ≤ 4 := by
    rw [norm_smul,Complex.norm_ofNat]
    linarith [norm_spinAxis_le .z (x+1)]
  exact (norm_sub_le_of_le (norm_add_le_of_le (h x (x+2)) (h (x+2) x)) h₂).trans_eq
    (by norm_num)

theorem state_KOp (hh : p.h = 0) (x : ℤ) : state p (KOp x) = 0 := by
  have h (i j : ℤ) : state p (axisBilinear .z i j) = 0 := by
    rw [← state_spinRotation p hh swapRot,swap_z]
    have he : axisBilinear .x i j = (1/2:ℂ) •
        (E annihilate i up j (opp up) + E annihilate i down j (opp down)) := rfl
    rw [he,map_smul,map_add,state_transverse,state_transverse,add_zero,smul_zero]
  rw [KOp_axis,map_sub,map_add,h,h,map_smul,state_spinAxis p _ _ hh,smul_zero,add_zero,sub_zero]

/-- A half-turn about axis three. -/
def halfTurn : ChainAlg ≃⋆ₐ[ℂ] ChainAlg :=
  (spinRotation phaseRot).trans (spinRotation phaseRot)

theorem half_state (hh : p.h = 0) (A : ChainAlg) : state p (halfTurn A) = state p A := by
  rw [halfTurn,StarAlgEquiv.trans_apply,state_spinRotation p hh,state_spinRotation p hh]

theorem state_odd (hh : p.h = 0) (h : halfTurn A = -A) : state p A = 0 := by
  have he := half_state hh A
  rw [h,map_neg] at he
  exact neg_eq_self.mp he

theorem half_spin_x (i : ℤ) : halfTurn (spinAxis .x i) = -spinAxis .x i := by
  rw [halfTurn,StarAlgEquiv.trans_apply,(covariant_spinAxis i).px,(covariant_spinAxis i).py]

theorem half_spin_y (i : ℤ) : halfTurn (spinAxis .y i) = -spinAxis .y i := by
  rw [halfTurn,StarAlgEquiv.trans_apply,(covariant_spinAxis i).py,map_neg,
    (covariant_spinAxis i).px]

theorem half_current_x (i : ℤ) : halfTurn (currentAxis .x i) = -currentAxis .x i := by
  rw [halfTurn,StarAlgEquiv.trans_apply,(covariant_currentAxis i).px,(covariant_currentAxis i).py]

theorem half_current_y (i : ℤ) : halfTurn (currentAxis .y i) = -currentAxis .y i := by
  rw [halfTurn,StarAlgEquiv.trans_apply,(covariant_currentAxis i).py,map_neg,
    (covariant_currentAxis i).px]

theorem half_current_z (i : ℤ) : halfTurn (currentAxis .z i) = currentAxis .z i := by
  rw [halfTurn,StarAlgEquiv.trans_apply,(covariant_currentAxis i).pz,(covariant_currentAxis i).pz]

theorem half_KOp (i : ℤ) : halfTurn (KOp i) = KOp i := by
  rw [KOp_axis,halfTurn,StarAlgEquiv.trans_apply]
  simp only [map_sub,map_add,map_smul,phase_z,(covariant_spinAxis (i+1)).pz]

theorem state_even_odd (hh : p.h = 0) (ha : halfTurn A = A) (hb : halfTurn B = -B) :
    state p (jordan A B) = 0 := by
  apply state_odd hh
  rw [jordan,map_smul,map_add,map_mul (halfTurn),map_mul (halfTurn),ha,hb,
    neg_mul,mul_neg,← neg_add,smul_neg]

theorem half_COp (i j : ℤ) : halfTurn (COp i j) = COp i j := by
  rw [COp_eq_axis,map_sub,map_mul (halfTurn),map_mul (halfTurn),
    half_spin_x,half_spin_y,half_spin_y,half_spin_x,neg_mul_neg,neg_mul_neg]

theorem half_JSOp (x y : ℤ) : halfTurn (JSOp x y) = JSOp x y := by
  rw [JSOp_eq_axis,map_sub,map_mul (halfTurn),map_mul (halfTurn),
    half_current_x,half_spin_y,half_current_y,half_spin_x,neg_mul_neg,neg_mul_neg]

theorem state_crossSpin (hh : p.h = 0) (i j k : ℤ) : state p (crossSpin i j k) = 0 :=
  state_even_odd hh (half_COp i j) (half_spin_y k)

theorem state_crossCurrent (hh : p.h = 0) (i j x : ℤ) : state p (crossCurrent i j x) = 0 :=
  state_even_odd hh (half_COp i j) (half_current_y x)

theorem state_jsSpin (hh : p.h = 0) (k x y : ℤ) : state p (jsSpin k x y) = 0 :=
  state_even_odd hh (half_JSOp x y) (half_spin_y k)

theorem state_jSpin (hh : p.h = 0) (x k : ℤ) : state p (jSpin x k) = 0 :=
  state_even_odd hh (half_current_z x) (half_spin_y k)

theorem state_kSpin (hh : p.h = 0) (k x : ℤ) : state p (kSpin k x) = 0 :=
  state_even_odd hh (half_KOp x) (half_spin_y k)

theorem state_jCurrent (hh : p.h = 0) (x k : ℤ) : state p (jCurrent x k) = 0 :=
  state_even_odd hh (half_current_z x) (half_current_y k)

end Hubbard.Line.Cubic
