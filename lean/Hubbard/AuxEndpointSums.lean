module

public import Hubbard.AuxEndpointCoeff

/-!
# Expansion of the two boundary convolutions

At degrees two and three the remaining interval only contributes its
constant term and its total spin. The sign of the right boundary is
included in `right`, which multiplies the remaining interval on the right.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxEndpoint
open AuxSplit AuxPhysical AuxTile AuxRebuild AuxHermitian

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {L l r : ℕ} {c : Fin L → Spin → A} (U : ℝ)

theorem rebuild_zero (hc : CAR c) (l r : ℕ) :
    rebuild c U (Finset.range L) l r 0 = 1 := by
  rw [rebuild_herm U _ hc _ _ _ (by decide), intervalT, T, herm_fixed reflect_one]

theorem rebuild_one (hc : CAR c) (l r : ℕ) :
    rebuild c U (Finset.range L) l r 1 = aux (M c (sites L l r)) := by
  rw [rebuild_herm U _ hc _ _ _ (by decide), intervalT, herm_fixed (low_fixed _ _ _ _ (by decide)), T]

private lemma sum_left_pos {V : Type*} [AddCommMonoid V] (l r d : ℕ) (f : ℕ → V) :
    (∑ m ∈ Finset.Icc l r, if m = l+d then f m else 0) =
      if l+d ≤ r then f (l+d) else 0 := by
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_Icc, Nat.le_add_right, true_and]

private lemma sum_right_pos {V : Type*} [AddCommMonoid V] (l r d : ℕ) (f : ℕ → V) :
    (∑ m ∈ Finset.Icc l r, if r = m+d then f m else 0) =
      if l+d ≤ r then f (r-d) else 0 := by
  split
  · rw [Finset.sum_eq_single_of_mem (r-d) (Finset.mem_Icc.mpr (by omega))]
    · rw [ite_eq_left (by omega)]
    · exact fun m _ hm => ite_eq_right (by omega)
  · refine Finset.sum_eq_zero fun m hm => ite_eq_right ?_
    have := Finset.mem_Icc.mp hm
    omega

theorem left_sum_two (hc : CAR c) (hl : l < r) (hr : r ≤ L) :
    (∑ m ∈ Finset.Icc l r,
      conv (left c U l m) (rebuild c U (Finset.range L) m r) 2) =
      herm (siteTwo c U l) := by
  have he (m : ℕ) (hm : m ∈ Finset.Icc l r) :
      conv (left c U l m) (rebuild c U (Finset.range L) m r) 2 =
        if m = l+1 then herm (siteTwo c U l) else 0 := by
    have h := (Finset.mem_Icc.mp hm).2.trans hr
    simp [conv, Finset.sum_range_succ, left, h, rebuild_zero U hc]
  rw [Finset.sum_congr rfl he, sum_left_pos, ite_eq_left (by omega)]

theorem right_sum_two (hc : CAR c) (hl : l < r) (hr : r ≤ L) :
    (∑ m ∈ Finset.Icc l r,
      conv (rebuild c U (Finset.range L) l m) (right c U m r) 2) =
      -herm (siteTwo c U (r-1)) := by
  have he (m : ℕ) (_ : m ∈ Finset.Icc l r) :
      conv (rebuild c U (Finset.range L) l m) (right c U m r) 2 =
        if r = m+1 then -herm (siteTwo c U m) else 0 := by
    simp [conv, Finset.sum_range_succ, right, hr, rebuild_zero U hc]
  rw [Finset.sum_congr rfl he, sum_right_pos, ite_eq_left (by omega)]

theorem left_sum_three (hc : CAR c) (hl : l < r) (hr : r ≤ L) :
    (∑ m ∈ Finset.Icc l r,
      conv (left c U l m) (rebuild c U (Finset.range L) m r) 3) =
      herm (siteTwo c U l) * aux (M c (sites L (l+1) r)) +
      (herm (siteThree c U l) + if l+2 ≤ r then herm (bondLeft c U l) else 0) := by
  have he (m : ℕ) (hm : m ∈ Finset.Icc l r) :
      conv (left c U l m) (rebuild c U (Finset.range L) m r) 3 =
        (if m = l+1 then herm (siteTwo c U l) * aux (M c (sites L m r)) else 0) +
        ((if m = l+1 then herm (siteThree c U l) else 0) +
          (if m = l+2 then herm (bondLeft c U l) else 0)) := by
    have h := (Finset.mem_Icc.mp hm).2.trans hr
    simp [conv, Finset.sum_range_succ, left, h, rebuild_zero U hc, rebuild_one U hc, ite_mul]
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_add_distrib, sum_left_pos, ite_eq_left (show l+1 ≤ r by omega)]

theorem right_sum_three (hc : CAR c) (hl : l < r) (hr : r ≤ L) :
    (∑ m ∈ Finset.Icc l r,
      conv (rebuild c U (Finset.range L) l m) (right c U m r) 3) =
      (-herm (siteThree c U (r-1)) + if l+2 ≤ r then -herm (bondRight c U (r-2)) else 0) +
      aux (M c (sites L l (r-1))) * -herm (siteTwo c U (r-1)) := by
  have he (m : ℕ) (_ : m ∈ Finset.Icc l r) :
      conv (rebuild c U (Finset.range L) l m) (right c U m r) 3 =
        ((if r = m+1 then -herm (siteThree c U m) else 0) +
          (if r = m+2 then -herm (bondRight c U m) else 0)) +
        (if r = m+1 then aux (M c (sites L l m)) * -herm (siteTwo c U m) else 0) := by
    simp [conv, Finset.sum_range_succ, right, hr, rebuild_zero U hc, rebuild_one U hc, mul_ite]
  rw [Finset.sum_congr rfl he]
  simp only [Finset.sum_add_distrib, sum_right_pos, ite_eq_left (show l+1 ≤ r by omega)]

end Hubbard.AuxEndpoint
