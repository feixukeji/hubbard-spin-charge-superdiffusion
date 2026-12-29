module

public import Hubbard.CubicDiscarded
public import Hubbard.CubicFrozenRows

/-!
# Row estimates after signs, order restrictions and collision truncation

The two weights and the collision cutoff all contract the absolute
value at each point. In the Taylor terms the same weights apply to
both the difference and its leading part.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m g : ℕ} {G H : OldSites m → Kernel} {M ℓ d : ℝ}
  {f : Profile m} {i : Fin m}

theorem RowBound.dominate (h : RowBound G M)
    (he : ∀ r s t, ‖H t 0 r s‖ ≤ ‖G t 0 r s‖) : RowBound H M :=
  fun r s B => (Finset.sum_le_sum fun t _ =>
    pow_le_pow_left₀ (norm_nonneg _) (he r s t) 2).trans (h r s B)

theorem RowBound.offWeight (h : RowBound G M) : RowBound (fun t => offWeight (G t)) M := by
  apply h.dominate
  intro r s t
  have hs : ‖sign 0 r‖ ≤ 1 := by unfold sign; split_ifs <;> simp
  unfold Cubic.offWeight
  split
  · rw [norm_zero]
    exact norm_nonneg _
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hs

theorem RowBound.lastWeight (h : RowBound G M) : RowBound (fun t => lastWeight (G t)) M := by
  apply h.dominate
  intro r s t
  unfold Cubic.lastWeight
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem RowBound.ordered (h : RowBound G M) : RowBound (fun t => ordered (G t)) M := by
  apply h.dominate
  intro r s t
  unfold Cubic.ordered
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

theorem RowBound.rawOff (h : RowBound (fun t => diff (unpacked gevreyCutoff ℓ f t)) M) :
    RowBound (Cubic.rawOff ℓ f) M := h.offWeight

theorem RowBound.rawLast (h : RowBound (fun t => diff (unpacked gevreyCutoff ℓ f t)) M) :
    RowBound (Cubic.rawLast ℓ f) M := h.lastWeight

theorem RowBound.off_remainder
    (h : RowBound ((fun t => diff (unpacked gevreyCutoff ℓ f t)) - leading ℓ f) M) :
    RowBound (Cubic.rawOff ℓ f - newOff ℓ f) M := by
  have he : Cubic.rawOff ℓ f - newOff ℓ f =
      fun t => Cubic.offWeight (diff (unpacked gevreyCutoff ℓ f t) - leading ℓ f t) := by
    funext t x y z
    simp only [Pi.sub_apply,Cubic.rawOff,off,newOff,Cubic.offWeight]
    split <;> simp [mul_sub]
  rw [he]
  exact h.offWeight

theorem RowBound.last_remainder
    (h : RowBound ((fun t => diff (unpacked gevreyCutoff ℓ f t)) - leading ℓ f) M) :
    RowBound (Cubic.rawLast ℓ f - newLast ℓ f) M := by
  have he : Cubic.rawLast ℓ f - newLast ℓ f =
      fun t => Cubic.lastWeight (diff (unpacked gevreyCutoff ℓ f t) - leading ℓ f t) := by
    funext t x y z
    simp only [Pi.sub_apply,Cubic.rawLast,lastCoeff,newLast,Cubic.lastWeight]
    split <;> simp
  rw [he]
  exact h.lastWeight

theorem GridBound.ordered_row (h : GridBound none f M) (ℓ : ℝ) :
    RowBound (fun t => ordered (unpacked gevreyCutoff ℓ f t)) M :=
  RowBound.ordered (G := unpacked gevreyCutoff ℓ f)
    (fun r s B => h.unpacked_row gevreyCutoff_cutoff ℓ 0 r s B)

theorem GridBound.old_remainder
    (h : GridBound none (oldStep i f - partialAt (some i) f) M) (ℓ : ℝ) :
    RowBound (rawOld ℓ f i - oldLeading ℓ f i) M := by
  have he : rawOld ℓ f i - oldLeading ℓ f i =
      fun t => ordered (unpacked gevreyCutoff ℓ (oldStep i f - partialAt (some i) f) t) := by
    funext t x y z
    simp only [Pi.sub_apply,rawOld,oldLeading,ordered,unpacked,kernel,slice_sub]
    split <;> simp [mul_sub]
  rw [he]
  exact h.ordered_row ℓ

theorem retained_remainder (hℓ : 1 ≤ ℓ) (u : ℝ) (hM : 0 ≤ M)
    (hr : RowBound (G-H) M)
    (hg : ∀ r s t, G t 0 r s ≠ 0 → Nearby g (d-2*ℓ-3) t ![0,r,s])
    (hh : ∀ r s t, H t 0 r s ≠ 0 → Nearby g (d-2*ℓ-3) t ![0,r,s]) :
    TripleBound ℓ d g (retain u (G-H)) ((10*ℓ)^2) M := by
  refine ⟨hM,hr.dominate (fun r s t => retain_le u _ t 0 r s),
    fun T hT _ => (Nat.cast_le.mpr (Finset.card_le_card hT)).trans (card_double_window hℓ),?_⟩
  intro r s t ht
  have hn : G t 0 r s - H t 0 r s ≠ 0 := right_ne_zero_of_mul ht
  by_cases he : G t 0 r s = 0
  · apply hh
    intro h
    exact hn (by rw [he,h,sub_self])
  · exact hg _ _ _ he

end Hubbard.Line.Cubic
