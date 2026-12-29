module

public import Hubbard.RingTripleLimitLocal

/-!
# Decay away from the comparison window

Translate the current to the origin without permuting the three operators.
The radii of the two translated spins determine an ordered cumulant bound,
also when the original current bond straddles the periodic seam.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingTripleLimit
open Fock CARTrace RingWindow Finset

variable (p : Model) (a b : Axis) {n d : ℕ} {x : ℤ} [NeZero n]

private def coord (i : Fin (2*n)) := pos (addSite (2*n) i)

private theorem anchor_mem (hn : 8 ≤ n) :
    RingWindow.bond .spin n 0 ∈ evenSupp n (box 1 : Set ℤ) := by
  apply evenAlg_le
  apply current_even
  · change pos (addSite (2*n) (place n 0)) ∈ box 1
    rw [place_pos (mem_offsets.mpr (by omega)), mem_box]; omega
  · change pos (addSite (2*n) (place n (0+1))) ∈ box 1
    rw [place_pos (mem_offsets.mpr (by omega)), mem_box]; omega

private theorem centered_bound (hh : p.h = 0) (hn : 8 ≤ n) (i j : Fin (2*n)) :
    ‖ringExpect p (RingWindow.bond .spin n 0 * (S a i * S b j))‖ ≤
      (4 * Cumulant.cost 2) *
        seamRate p ^ (max (coord i).natAbs (coord j).natAbs / 3 - 2) := by
  let X : Fin 2 → Chain.Space (2*n) := ![S a i, S b j]
  let y : Fin 2 → ℤ := ![coord i, coord j]
  let D := max (coord i).natAbs (coord j).natAbs
  have hX (t : Fin 2) (_ : t ∈ univ) :
      X t ∈ evenAlg annihilator (ringShell n (y t) 1) := by
    fin_cases t
    · exact S_even a (i := i) (T := ringShell n (coord i) 1)
        ⟨Nat.le_succ _, Nat.le_succ _⟩
    · exact S_even b (i := j) (T := ringShell n (coord j) 1)
        ⟨Nat.le_succ _, Nat.le_succ _⟩
  have hD : D ∈ insert 0 (univ.image fun t => (y t).natAbs) := by
    apply mem_insert_of_mem
    rcases le_total (coord i).natAbs (coord j).natAbs with h|h
    · exact mem_image.mpr ⟨1, mem_univ _, (max_eq_right h).symm⟩
    · exact mem_image.mpr ⟨0, mem_univ _, (max_eq_left h).symm⟩
  have hx (t : Fin 2) : ringExpect p (X t) = 0 := by
    fin_cases t
    · exact S_zero p a hh i
    · exact S_zero p b hh j
  have h0 : ringExpect p (RingWindow.bond .spin n 0) = 0 := ring_centered p .spin _ _
  have he := ring_ordered_radius p (NeZero.pos n) (anchor_mem hn) hX hD
  rw [Cumulant.ordered_three h0 hx, card_univ, Fintype.card_fin, Fin.prod_univ_two] at he
  have hnorm : ‖RingWindow.bond .spin n 0‖ * (‖X 0‖ * ‖X 1‖) ≤ 2 :=
    (mul_le_mul (norm_ringCurrent .spin _ _)
      (mul_le_mul (S_norm a i) (S_norm b j) (norm_nonneg _) zero_le_one)
      (by positivity) (by norm_num)).trans (by norm_num)
  have hp := seamRate_pos p
  refine he.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnorm
    (by positivity)) (Cumulant.cost_nonneg _)).trans_eq ?_)
  change Cumulant.cost 2 * (2 * seamRate p ^ (D / 3 - 2) * 2) =
    4 * Cumulant.cost 2 * seamRate p ^ (D / 3 - 2)
  ring

private theorem neg_radius (hx : x ∈ offsets n) :
    (coord (place n (-x))).natAbs = x.natAbs := by
  rw [mem_offsets] at hx
  unfold coord
  by_cases h : -x = n
  · rw [h, place_pos_end]; omega
  rw [place_pos (mem_offsets.mpr (by omega)), Int.natAbs_neg]

theorem far (hh : p.h = 0) (hn : 8 ≤ n) (hd : d < n) (hx : x ∈ offsets n)
    (hfar : n/4 < d ∨ n/4 < x.natAbs) :
    ∃ s : ℕ, n+d+x.natAbs ≤ 128*s+128 ∧
      ‖ringTerm p a b n d x‖ ≤ (4 * Cumulant.cost 2) * seamRate p ^ s := by
  let i := place n (-x)
  let j := place n (d + -x)
  let D := max (coord i).natAbs (coord j).natAbs
  have hi : x.natAbs ≤ D := (neg_radius hx).symm.le.trans (le_max_left ..)
  have hj : d ≤ (coord j).natAbs + x.natAbs :=
    (place_abs (n := n) (x := d) (mem_offsets.mpr (by omega)) (y := -x)
      (R := x.natAbs) (by simp)).1
  have hd' : d ≤ 2*D := by
    have : (coord j).natAbs ≤ D := le_max_right ..
    omega
  refine ⟨D/3-2, by omega, ?_⟩
  have hc : ringShift ((-x : ℤ) : Fin (2*n)) (RingWindow.bond .spin n x) =
      RingWindow.bond .spin n 0 := by
    rw [bond_translate .spin x, ← ringShift_add, Int.cast_neg, neg_add_cancel, ringShift_zero]
  rw [ringTerm, ← ringShift_expect p ((-x : ℤ) : Fin (2*n)), map_mul, hc, map_mul,
    S_shift, S_shift, ← place_add, ← place_add, zero_add]
  exact centered_bound p a b hh hn i j

end Hubbard.Line.RingTripleLimit
