module

public import Hubbard.AuxRebuildLow

/-!
# Rebuild the interval matrix from Hermitian tiles

The first tile is on the left. The remaining interval is rebuilt at
every order, with the empty tiling contributing the constant identity.
Through degree three this procedure is exactly the Hermitian projection
of the original interval matrix. Reflection fixes all coefficients.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxRebuild
open AuxSplit AuxPhysical AuxTile AuxHermitian

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {L l r : ℕ} (c : Fin L → Spin → A) (U : ℝ) (B : Finset ℕ)

/-- Sum over ordered tilings, separating the case of exactly one tile. -/
def rebuild (l r : ℕ) : ℕ → Mat A :=
  if l < r then fun k =>
    W' c U B l r k + ∑ m ∈ Finset.Ioo l r,
      if _h : l < m ∧ m < r then conv (W' c U B l m) (rebuild m r) k else 0
  else fun k => if k = 0 then 1 else 0
termination_by r - l
decreasing_by omega

omit [StarModule ℂ A] in
theorem rebuild_empty (h : r ≤ l) (k : ℕ) :
    rebuild c U B l r k = if k = 0 then 1 else 0 := by
  rw [rebuild, ite_eq_right (not_lt.mpr h)]

omit [StarModule ℂ A] in
theorem rebuild_eq (h : l < r) (k : ℕ) :
    rebuild c U B l r k = W' c U B l r k +
      ∑ m ∈ Finset.Ioo l r, conv (W' c U B l m) (rebuild c U B m r) k := by
  rw [rebuild, ite_eq_left h]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finset.mem_Ioo.mp hm, and_self, dite_true]

theorem rebuild_mem (l r k : ℕ) : MatIn (localAlg c l r) (rebuild c U B l r k) := by
  induction hn : r-l using Nat.strong_induction_on generalizing l k with
  | ind n ih =>
    by_cases hl : l < r
    · rw [rebuild_eq c U B hl]
      refine (W'_mem c U B l r k).add (MatIn.sum fun m hm => ?_)
      obtain ⟨hm₁, hm₂⟩ := Finset.mem_Ioo.mp hm
      exact MatIn.convolution (fun j => (W'_mem c U B l m j).mono (localAlg_mono c le_rfl hm₂.le))
        (fun j => (ih (r-m) (by omega) m j rfl).mono (localAlg_mono c hm₁.le le_rfl)) k
    · rw [rebuild_empty c U B (le_of_not_gt hl)]
      split
      · exact MatIn.one
      · exact MatIn.zero

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem reflect_sum {ι : Type*} (s : Finset ι) (f : ι → Mat A) :
    reflect (∑ i ∈ s, f i) = ∑ i ∈ s, reflect (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, reflect_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, reflect_add, ih]

omit [StarModule ℂ A] in
theorem herm_add (X Y : Mat A) : herm (X + Y) = herm X + herm Y := by
  rw [herm, reflect_add, add_add_add_comm, smul_add]
  rfl

variable {c}

/-- There is no degree restriction on the reflection identity. -/
theorem reflect_rebuild (hc : CAR c) (l r k : ℕ) :
    reflect (rebuild c U B l r k) = rebuild c U B l r k := by
  induction hn : r-l using Nat.strong_induction_on generalizing l k with
  | ind n ih =>
    by_cases hl : l < r
    · rw [rebuild_eq c U B hl, reflect_add, reflect_W', reflect_sum]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hm₁, hm₂⟩ := Finset.mem_Ioo.mp hm
      unfold conv
      rw [reflect_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [reflect_mul (apart_of_mem hc (W'_mem c U B l m j) (rebuild_mem c U B m r (k-j))),
        reflect_W', ih (r-m) (by omega) m (k-j) rfl]
    · rw [rebuild_empty c U B (le_of_not_gt hl)]
      split
      · exact reflect_one
      · exact reflect_zero

theorem trace_rebuild_self (hc : CAR c) (l r k : ℕ) :
    star (Matrix.trace (rebuild c U B l r k)) = Matrix.trace (rebuild c U B l r k) :=
  trace_self (reflect_rebuild U B hc l r k)

/-- Through degree three a product contains at most one tile of degree
greater than one. Thus the Hermitian projection commutes with rebuilding. -/
theorem rebuild_herm (hc : CAR c) (l r k : ℕ) (hk : k ≤ 3) :
    rebuild c U B l r k = herm (intervalT c U B l r k) := by
  induction hn : r-l using Nat.strong_induction_on generalizing l k with
  | ind n ih =>
    by_cases hl : l < r
    · have ht : intervalT c U B l r k = W c U B l r k +
          ∑ m ∈ Finset.Ioo l r, conv (W c U B l m) (intervalT c U B m r) k := by
        rw [W_eq c U B hl, sub_add_cancel]
      rw [rebuild_eq c U B hl, ht, herm_add, herm_sum, W', ite_eq_left hk]
      congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨hm₁, hm₂⟩ := Finset.mem_Ioo.mp hm
      have he := herm_convolution (W c U B l m) (intervalT c U B m r) k hk
        (fun i j _ => apart_of_mem hc (W_mem c U B l m i) (intervalT_mem c U B m r j))
        (W_low_fixed U B hc l m) (low_fixed c (sites L m r) (Y c U (sites L m r) (bonds L B m r)))
      unfold conv
      rw [he]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [W', ite_eq_left (hjk.trans hk), ih (r-m) (by omega) m (k-j) (by omega) rfl]
    · have h := le_of_not_gt hl
      rw [rebuild_empty c U B h, intervalT_empty c U B h]
      split
      · exact (herm_fixed reflect_one).symm
      · exact herm_zero.symm

end Hubbard.AuxRebuild
