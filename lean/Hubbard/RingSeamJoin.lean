module

public import Hubbard.RingSeamJoinHamiltonian

/-!
# Differentiating a marked ring tiling at the seam

Expose the final tile, cycle it to the front of the auxiliary trace
and move the origin to that tile. The seam then acts on the first two
tiles. The marked site is in the second one, including when there are
exactly two tiles.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open AuxConvolution AuxTile AuxRebuild AuxEnds AuxSplit Finset
open scoped Fin.CommRing

variable {L : ℕ} {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
  (c : Fin L → Spin → A) (U : ℝ)

/-- Two adjacent tiles differentiated by their common hopping term, with
the mark in the latter tile. -/
def pairLast : Series (Mat A) := fun l r k =>
  ∑ m ∈ Icc l r, matrixDeriv (AuxInsertion.join c m)
    (conv (W' c U (range L) l m) (mark (W' c U (range L)) m r) k)

omit [StarRing A] in
theorem trace_matrixDeriv (K : A) (X : Mat A) :
    Matrix.trace (matrixDeriv K X) = deriv K (Matrix.trace X) := by
  simp only [Matrix.trace, Matrix.diag_apply, matrixDeriv_apply, map_sum]

variable {c} [StarModule ℂ A]

/-- The joining term commutes with the suffix beyond the marked tile. -/
theorem pairLast_product (hc : CAR c) (l r k : ℕ) :
    (pairLast c U ⋆ᵢ rebuild c U (range L)) l r k =
      ∑ m ∈ Icc l r, matrixDeriv (AuxInsertion.join c m)
        (conv (W' c U (range L) l m) ((mark (W' c U (range L)) ⋆ᵢ rebuild c U (range L)) m r) k) := by
  let X := W' c U (range L)
  let T := rebuild c U (range L)
  let F := fun m n i => matrixDeriv (AuxInsertion.join c m) (conv (X l m) (mark X m n) i)
  calc
    _ = ∑ n ∈ Icc l r, ∑ m ∈ Icc l n, conv (F m n) (T n r) k :=
      sum_congr rfl fun n _ => AuxInsertion.conv_sum_left _ (fun m => F m n) _ _
    _ = ∑ m ∈ Icc l r, ∑ n ∈ Icc m r, conv (F m n) (T n r) k :=
      AuxInsertion.triangle l r fun m n => conv (F m n) (T n r) k
    _ = _ := by
      refine sum_congr rfl fun m _ => ?_
      unfold product
      rw [AuxInsertion.conv_sum_right, map_sum]
      refine sum_congr rfl fun n hn => ?_
      rw [← conv_assoc]
      rcases (mem_Icc.mp hn).1.eq_or_lt with h|h
      · subst n
        simp [F, conv, mark]
      · simp only [F, X, T, conv, map_sum, matrixDeriv_mul,
          AuxInsertion.join_suffix U hc h, mul_zero, add_zero]

variable [NeZero L]

omit [StarModule ℂ A] in
private theorem expose_last (hc : CAR c) (hL : 6 < L) (a : Fin L) (k : ℕ) :
    (mark (tile c U a) ⋆ᵢ tiled c U a) 0 L k =
      (mark (tile c U a) ⋆ᵢ tiled c U a ⋆ᵢ tile c U a) 0 L k := by
  have ht : tiled c U a ⋆ᵢ inverse (read c a) U (range L) = δ :=
    AuxInsertion.last_all _ _ _
  have h : ((mark (tile c U a) ⋆ᵢ tiled c U a) ⋆ᵢ inverse (read c a) U (range L)) 0 L k =
      mark (tile c U a) 0 L k := by
    rw [product_assoc, ht, right_id _ (Nat.zero_le L)]
  have hz : tile c U a 0 L k = 0 :=
    AuxInsertion.tile_short U (read_car hc a) (range L) 0 L k (Or.inl (by omega))
  rw [show inverse (read c a) U (range L) = δ - tile c U a from rfl, sub_right,
    Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, right_id _ (Nat.zero_le L),
    show mark (tile c U a) 0 L k = 0 by rw [mark, hz, smul_zero], sub_eq_zero] at h
  exact h

/-- Move a nonempty final tile to the front. The empty-prefix and
empty-suffix terms vanish before the change of seam is needed. -/
private theorem rotate_seam (hc : CAR c) {P : Family L A}
    (hp : Coherent P) (hs : Supported c P) (he : ∀ a i, P a 0 0 i = 0) (k : ℕ) :
    (∑ a : Fin L, deriv (seam (read c a))
      (Matrix.trace ((P a ⋆ᵢ tile c U a) 0 L k))) =
    ∑ a : Fin L, ∑ m ∈ Icc 0 L, deriv (AuxInsertion.join (read c a) m)
      (Matrix.trace (conv (tile c U a 0 m) (P a m L) k)) := by
  simp only [product, Matrix.trace_sum, map_sum]
  rw [sum_comm, sum_comm (s := univ) (t := Icc 0 L)]
  refine sum_bij (fun j _ => L-j) ?_ ?_ ?_ ?_
  · intro j _; rw [mem_Icc]; omega
  · intro i hi j hj hij
    rw [mem_Icc] at hi hj
    omega
  · intro m hm
    rw [mem_Icc] at hm
    exact ⟨L-m, mem_Icc.mpr (by omega), by omega⟩
  · intro j hj
    have hjL := (mem_Icc.mp hj).2
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (j : Fin L)) (fun a =>
      deriv (AuxInsertion.join (read c a) (L-j))
        (Matrix.trace (conv (tile c U a 0 (L-j)) (P a (L-j) L) k))))
    refine sum_congr rfl fun a _ => ?_
    change _ = deriv (AuxInsertion.join (read c (a+j)) (L-j))
      (Matrix.trace (conv (tile c U (a+j) 0 (L-j)) (P (a+j) (L-j) L) k))
    have hx := coherent_tile c U a j (L-j) (by omega)
    rw [Nat.add_sub_of_le hjL] at hx
    have ha (i t : ℕ) : AuxHermitian.Apart (P a 0 j i) (tile c U a j L t) :=
      apart_of_mem (read_car hc a) (hs a 0 j i (Nat.zero_le _) hjL)
        (supported_tile c U a j L t hjL le_rfl)
    rw [← hx, hp.turn hjL, conv_cycle ha]
    by_cases hj₀ : j = 0
    · subst j
      simp [conv, he]
    rcases hjL.eq_or_lt with hj'|hj'
    · subst j
      simp [conv, tile, W'_empty (read c a) U (range L) le_rfl]
    · rw [seam_join c a (Nat.pos_of_ne_zero hj₀) hj']

/-- Differentiation across the seam equals the closed two-tile insertion
with the mark on the second tile, at every coefficient. -/
theorem seam_trace (hc : CAR c) (hL : 6 < L) (k : ℕ) :
    (∑ a : Fin L, deriv (seam (read c a))
      (Matrix.trace ((mark (tile c U a) ⋆ᵢ tiled c U a) 0 L k))) =
      close (times (fun a => pairLast (read c a) U) (tiled c U)) k := by
  let P := times (fun a => mark (tile c U a)) (tiled c U)
  have hp : Coherent P := (coherent_tile c U).mark.times (coherent_tiled c U)
  have hs : Supported c P := (supported_tile c U).mark.times (supported_tiled c U)
  have he (a : Fin L) (i : ℕ) : P a 0 0 i = 0 := by
    simp [P, times, product, conv, mark]
  calc
    _ = ∑ a : Fin L, deriv (seam (read c a)) (Matrix.trace ((P a ⋆ᵢ tile c U a) 0 L k)) :=
      sum_congr rfl fun a _ => congrArg (fun X : Mat A => AuxEnds.deriv (seam (read c a)) (Matrix.trace X))
        (expose_last U hc hL a k)
    _ = _ := by
      rw [rotate_seam U hc hp hs he]
      refine sum_congr rfl fun a _ => ?_
      change _ = Matrix.trace ((pairLast (read c a) U ⋆ᵢ rebuild (read c a) U (range L)) 0 L k)
      rw [pairLast_product U (read_car hc a), Matrix.trace_sum]
      exact sum_congr rfl fun _ _ => (trace_matrixDeriv _ _).symm

end Hubbard.RingSeries
