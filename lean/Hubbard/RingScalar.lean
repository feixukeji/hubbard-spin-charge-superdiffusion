module

public import Hubbard.RingScalarHerm

/-!
# Every cyclic trace coefficient commutes with total spin

The total spin is unchanged by the choice of origin. Joint covariance
passes through both interval recursions and the marked product before
taking the auxiliary trace. There is no restriction on the degree or
the interaction strength.
-/

@[expose] public section
noncomputable section

namespace Hubbard.RingScalar
open AuxSplit AuxPhysical AuxTile AuxConvolution AuxRebuild RingSeries
open scoped Fin.CommRing

variable {A : Type*} [Ring A]

theorem commute_conv {D : Mat A} {F G : ℕ → Mat A}
    (hF : ∀ i, Commute D (F i)) (hG : ∀ j, Commute D (G j)) (k : ℕ) :
    Commute D (conv F G k) :=
  Commute.sum_right _ _ _ fun i _ => (hF i).mul_right (hG (k-i))

variable {L : ℕ} [StarRing A] [Algebra ℂ A]
  {c : Fin L → Spin → A} (U : ℝ) (B : Finset ℕ) {a : Fin 3}

theorem joint_intervalT (hc : CAR c) (a : Fin 3) (l r k : ℕ) :
    Commute (joint (M c Finset.univ) a) (intervalT c U B l r k) :=
  joint_T (rot_M hc _) (rot_Y hc U _ _) a k

theorem joint_W (hc : CAR c) (a : Fin 3) (l r k : ℕ) :
    Commute (joint (M c Finset.univ) a) (W c U B l r k) := by
  induction r using Nat.strong_induction_on generalizing k with
  | ind r ih =>
    by_cases h : l < r
    · rw [W_eq c U B h]
      refine (joint_intervalT U B hc a l r k).sub_right (Commute.sum_right _ _ _ fun m hm => ?_)
      exact commute_conv (ih m (Finset.mem_Ioo.mp hm).2) (joint_intervalT U B hc a m r) k
    · rw [W_empty c U B (le_of_not_gt h)]
      exact Commute.zero_right _

theorem joint_W' (hc : CAR c) (ha : a ≠ 1) (l r k : ℕ) :
    Commute (joint (M c Finset.univ) a) (W' c U B l r k) := by
  unfold W'
  split
  · exact joint_herm ha (twice_total_self c ha) (joint_W U B hc a l r k)
  · exact Commute.zero_right _

theorem joint_rebuild (hc : CAR c) (ha : a ≠ 1) (l r k : ℕ) :
    Commute (joint (M c Finset.univ) a) (rebuild c U B l r k) := by
  induction hn : r-l using Nat.strong_induction_on generalizing l k with
  | ind n ih =>
    by_cases h : l < r
    · rw [rebuild_eq c U B h]
      refine (joint_W' U B hc ha l r k).add_right (Commute.sum_right _ _ _ fun m hm => ?_)
      have hlm := (Finset.mem_Ioo.mp hm).1
      exact commute_conv (joint_W' U B hc ha l m) (fun j => ih (r-m) (by omega) m j rfl) k
    · rw [rebuild_empty c U B (le_of_not_gt h)]
      split
      · exact Commute.one_right _
      · exact Commute.zero_right _

variable [NeZero L]

theorem M_read (c : Fin L → Spin → A) (z : Fin L) :
    M (RingSeries.read c z) Finset.univ = M c Finset.univ := by
  have h (i : Fin L) : S (RingSeries.read c z) i = S c (i+z) := rfl
  simp only [M,h]
  exact Equiv.sum_comp (Equiv.addRight z) (S c)

theorem joint_marked (hc : CAR c) (ha : a ≠ 1) (z : Fin L) (l r k : ℕ) :
    Commute (joint (M c Finset.univ) a)
      (times (fun y => mark (tile c U y)) (tiled c U) z l r k) := by
  rw [← M_read c z,times,product]
  refine Commute.sum_right _ _ _ fun m _ => commute_conv (fun i => ?_) (fun j => ?_) k
  · exact (joint_W' U (Finset.range L) (read_car hc z) ha l m i).smul_right (m-l)
  · exact joint_rebuild U (Finset.range L) (read_car hc z) ha m r j

theorem real_axis_trace (hc : CAR c) (ha : a ≠ 1) (k : ℕ) :
    Commute (M c Finset.univ a) (ringTrace c U k) := by
  unfold ringTrace close
  apply Commute.smul_right
  exact Commute.sum_right _ _ _ fun z _ => physical_trace (joint_marked U hc ha z 0 L k)

end Hubbard.RingScalar

namespace Hubbard.RingSeries
open AuxPhysical RingScalar

/-- The full labelled ring trace is a spin scalar in every CAR representation.
The third commutation relation follows from `[M²,M⁰] = i M¹`. -/
theorem M_comm_ringTrace {L : ℕ} [NeZero L] {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    {c : Fin L → Spin → A} (hc : CAR c) (U : ℝ) (k : ℕ) (a : Fin 3) :
    Commute (M c Finset.univ a) (ringTrace c U k) := by
  by_cases ha : a = 1
  · subst a
    have hx := real_axis_trace U hc (by decide : (0:Fin 3) ≠ 1) k
    have hz := real_axis_trace U hc (by decide : (2:Fin 3) ≠ 1) k
    have h := (hz.mul_left hx).sub_left (hx.mul_left hz)
    have he : M c Finset.univ 2 * M c Finset.univ 0 - M c Finset.univ 0 * M c Finset.univ 2 =
        Complex.I • M c Finset.univ 1 := M_rotates_M hc Finset.univ 2 0
    rw [he] at h
    simpa only [inv_smul_smul₀ Complex.I_ne_zero] using h.smul_left Complex.I⁻¹
  · exact real_axis_trace U hc ha k

end Hubbard.RingSeries
