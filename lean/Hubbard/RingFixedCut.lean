module

public import Hubbard.RingFixedCutMark

/-!
# Exact difference between cyclic and open tilings at a fixed cut

Read the ring from the tile containing site zero. Offset zero accounts
for the complete open tiling. Positive offsets belong to tiles crossing
the cut and force both width and degree to lie between two and three.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open AuxTile AuxSplit AuxConvolution AuxRebuild Finset
open scoped Fin.CommRing

variable {L : ℕ} [NeZero L] {A : Type*} [Ring A]

theorem intervalWeight_sum (w : ℕ) (F : Fin L → A) :
    (∑ a, intervalWeight a 0 w • F a) = ∑ h ∈ Ico 0 w, F (-(h : Fin L)) := by
  simp only [intervalWeight,Finset.sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun h _ => ?_
  simp [add_eq_zero_iff_eq_neg,ite_smul]

variable [StarRing A] [Algebra ℂ A] (c : Fin L → Spin → A) (U : ℝ)

/-- Contribution of a tile of width `w` whose `h`-th site is zero,
with the complementary interval rebuilt at every remaining degree. -/
def cutContribution (k w h : ℕ) :=
  Matrix.trace (conv (tile c U (-(h:Fin L)) 0 w) (tiled c U (-(h:Fin L)) w L) k)

theorem fixedMark_expansion (k : ℕ) :
    close (times (fun a => fixedMark a (tile c U a)) (tiled c U)) k =
      ∑ w ∈ Icc 0 L, ∑ h ∈ Ico 0 w, cutContribution c U k w h := by
  simp only [close,times,product,Matrix.trace_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  refine Eq.trans ?_ (intervalWeight_sum w (fun a : Fin L =>
    Matrix.trace (conv (tile c U a 0 w) (tiled c U a w L) k)))
  refine sum_congr rfl fun a _ => ?_
  simp only [conv,fixedMark,smul_mul_assoc,← Finset.smul_sum,Matrix.trace_smul]

theorem cutContribution_zero_width (k h : ℕ) : cutContribution c U k 0 h = 0 := by
  simp [cutContribution,conv,tile,W'_empty _ _ _ le_rfl]

theorem fixedMark_open (k : ℕ) :
    (∑ w ∈ Icc 0 L, cutContribution c U k w 0) =
      Matrix.trace (rebuild c U (range L) 0 L k) := by
  have hz : read c 0 = c := by funext i; simp [read]
  have h := first_tile c U (range L) (Nat.zero_le L) k
  rw [inverse,sub_left,Pi.sub_apply,Pi.sub_apply,Pi.sub_apply,left_id _ (Nat.zero_le L),
    δ,ite_eq_right (by have := NeZero.ne L; simp [Ne.symm this]),sub_eq_zero] at h
  have ht := congrArg Matrix.trace h.symm
  rw [product,Matrix.trace_sum] at ht
  simpa only [cutContribution,Nat.cast_zero,neg_zero,tile,tiled,hz] using ht

theorem cutContribution_split (k w : ℕ) :
    (∑ h ∈ Ico 0 w, cutContribution c U k w h) =
      cutContribution c U k w 0 + ∑ h ∈ Ico 1 w, cutContribution c U k w h := by
  by_cases hw : w = 0
  · simp [hw,cutContribution_zero_width]
  rw [← sum_Ico_consecutive (cutContribution c U k w) (by decide : 0 ≤ (1:ℕ))
    (show 1 ≤ w by omega)]
  simp

variable {c}

private theorem crossing_tile_zero (hc : CAR c) (a : Fin L) {w d : ℕ} (hw : 2 ≤ w)
    (h : 3 < w ∨ d < 2 ∨ 3 < d) : tile c U a 0 w d = 0 := by
  unfold tile
  by_cases hd : d ≤ 3
  · exact W'_short U _ (read_car hc a) (by omega)
  · rw [W',ite_eq_right hd]

theorem cutContribution_degrees (hc : CAR c) (k h : ℕ) {w : ℕ} (hw : 2 ≤ w) :
    cutContribution c U k w h =
      ∑ d ∈ Icc 2 (min k 3), Matrix.trace
        (tile c U (-(h:Fin L)) 0 w d * tiled c U (-(h:Fin L)) w L (k-d)) := by
  rw [cutContribution,conv,Matrix.trace_sum]
  symm
  apply sum_subset
  · intro d hd
    rw [mem_Icc] at hd
    rw [mem_range]
    omega
  · intro d hd hd'
    rw [mem_range] at hd
    rw [mem_Icc] at hd'
    rw [crossing_tile_zero U hc _ hw (by omega),zero_mul,Matrix.trace_zero]

theorem cutContribution_wide (hc : CAR c) (k h : ℕ) {w : ℕ} (hw : 3 < w) :
    cutContribution c U k w h = 0 := by
  rw [cutContribution,conv]
  simp only [crossing_tile_zero U hc _ (show 2 ≤ w by omega) (Or.inl hw),
    zero_mul,sum_const_zero,Matrix.trace_zero]

variable [StarModule ℂ A]

/-- Each crossing tile is counted by its width, the strictly positive
offset of site zero, and its degree. The open term uses the original
origin and has no normalising factor. -/
theorem ringTrace_fixed_cut (hc : CAR c) (hL : 6 ≤ L) (k : ℕ) :
    ringTrace c U k = Matrix.trace (rebuild c U (range L) 0 L k) +
      ∑ w ∈ Icc (2:ℕ) 3, ∑ h ∈ Ico (1:ℕ) w, ∑ d ∈ Icc 2 (min k 3),
        Matrix.trace (tile c U (-(h:Fin L)) 0 w d * tiled c U (-(h:Fin L)) w L (k-d)) := by
  rw [ringTrace_fixedMark U hc,fixedMark_expansion]
  simp_rw [cutContribution_split c U k]
  rw [sum_add_distrib,fixedMark_open,add_right_inj]
  symm
  refine sum_subset_zero_on_sdiff (s₁ := Icc 2 3) (s₂ := Icc 0 L)
    (g := fun w => ∑ h ∈ Ico 1 w, cutContribution c U k w h) ?_ ?_ ?_
  · intro w hw
    rw [mem_Icc] at hw ⊢
    omega
  · intro w hw
    have hnot := (mem_sdiff.mp hw).2
    rw [mem_Icc] at hnot
    refine sum_eq_zero fun h hh => ?_
    rw [mem_Ico] at hh
    exact cutContribution_wide U hc k h (by omega)
  · intro w hw
    exact sum_congr rfl fun h _ => (cutContribution_degrees U hc k h (mem_Icc.mp hw).1).symm

end Hubbard.RingSeries
