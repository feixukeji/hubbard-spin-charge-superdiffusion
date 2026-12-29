module

public import Hubbard.AuxEndpointSums

/-!
# Boundary identity for the rebuilt matrix of any subinterval

`ends` is the interval convolution identity through degree three, with
the full internal current and zero field. It includes the empty interval.
-/

@[expose] public section
noncomputable section
namespace Hubbard.AuxEndpoint
open AuxSplit AuxPhysical AuxTile AuxRebuild AuxEnds AuxHermitian

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {L l r k : ℕ} {c : Fin L → Spin → A} {U : ℝ}

omit [StarModule ℂ A] in
private lemma herm_sub (X Y : Mat A) : herm (X - Y) = herm X - herm Y := by
  apply eq_sub_of_add_eq
  rw [← herm_add, sub_add_cancel]

omit [StarRing A] [StarModule ℂ A] in
private lemma matrixDeriv_one (K : A) : matrixDeriv K 1 = 0 := by
  apply Matrix.ext
  intro i j
  by_cases h : i = j <;> simp [matrixDeriv_apply, deriv_apply, h, Ring.lie_def]

private lemma siteTwo_mem (c : Fin L → Spin → A) (U : ℝ) (i : ℕ) (hi : i < L) :
    MatIn (localAlg c i (i+1)) (siteTwo c U i) := by
  have h := intervalT_mem c U (Finset.range L) i (i+1) 1
  have he : intervalT c U (Finset.range L) i (i+1) = T (spinAt c i) 0 := by
    rw [spinAt, dite_eq_left hi]
    exact intervalT_single c U _ ⟨i, hi⟩
  rw [he, T] at h
  exact h.smul _

private lemma herm_three (hc : CAR c) (hU : U ≠ 0) (μ : ℝ) (hl : l < r) (hr : r ≤ L) :
    herm (matrixDeriv (ham c U μ l r) (intervalT c U (Finset.range L) l r 3)) =
      (∑ m ∈ Finset.Icc l r, conv (left c U l m) (rebuild c U (Finset.range L) m r) 3) +
      ∑ m ∈ Finset.Icc l r, conv (rebuild c U (Finset.range L) l m) (right c U m r) 3 := by
  have hm (a b : ℕ) : MatIn (localAlg c a b) (aux (M c (sites L a b))) :=
    intervalT_mem c U (Finset.range L) a b 1
  have hf (a b : ℕ) : reflect (aux (M c (sites L a b))) = aux (M c (sites L a b)) :=
    low_fixed c (sites L a b) 0 1 (by decide)
  have hs : MatIn (localAlg c (r-1) r) (siteTwo c U (r-1)) := by
    have h := siteTwo_mem c U (r-1) (by omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ r by omega)] at h
  have hleft := apart_of_mem hc (siteTwo_mem c U l (by omega)) (hm (l+1) r)
  have hright := apart_of_mem hc (hm l (r-1)) hs
  rw [deriv_three hc hU μ hl hr, left_sum_three U hc hl hr, right_sum_three U hc hl hr,
    herm_add, herm_add, herm_sub, herm_sub, herm_mul hleft (Or.inr (hf _ _)),
    herm_mul hright (Or.inl (hf _ _)), herm_fixed (hf (l+1) r), herm_fixed (hf l (r-1)),
    mul_neg]
  split
  · rw [herm_sub]
    abel
  · rw [herm_zero]
    abel

/-- Formula (ends) on `[l,r)`, for an arbitrary CAR representation,
including the singleton and the constant empty tiling. -/
theorem ends (hc : CAR c) (hU : U ≠ 0) (μ : ℝ) (hl : l ≤ r) (hr : r ≤ L) (hk : k ≤ 3) :
    matrixDeriv (ham c U μ l r) (rebuild c U (Finset.range L) l r k) =
      (∑ m ∈ Finset.Icc l r, conv (left c U l m) (rebuild c U (Finset.range L) m r) k) +
      ∑ m ∈ Finset.Icc l r, conv (rebuild c U (Finset.range L) l m) (right c U m r) k := by
  rcases hl.eq_or_lt with he | hlt
  · subst r
    rw [rebuild_empty c U _ le_rfl]
    simp only [Finset.Icc_self, Finset.sum_singleton, conv, left_empty c U le_rfl,
      right_empty c U le_rfl, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    split
    · exact matrixDeriv_one _
    · exact map_zero _
  have hK : star (ham c U μ l r) = ham c U μ l r := hc.hamiltonian_selfAdjoint _ _ _ _ _
  rw [rebuild_herm U _ hc _ _ _ hk, ← herm_deriv hK]
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
  · rw [intervalT, T, matrixDeriv_one, herm_zero]
    simp [conv]
  · rw [deriv_one hc U μ hlt hr, herm_zero]
    simp [conv, Finset.sum_range_succ]
  · rw [deriv_two hc hU μ hlt hr, left_sum_two U hc hlt hr, right_sum_two U hc hlt hr,
      herm_sub, sub_eq_add_neg]
  · exact herm_three hc hU μ hlt hr

end Hubbard.AuxEndpoint
