module

public import Hubbard.RingProgram

/-!
# Degree-two choices in a simultaneous transition

Discard the slots whose endpoints agree, retaining the order of the
remaining slots. Each of them contributes positive degree. A term of
degree two therefore comes from a single slot or two degree-one slots.
The latter are concatenated in increasing order, without symmetrizing `F`.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Finset

def oneMass (F : Shape → ℂ) (S : Multiset Shape) := (S.map F).sum

def twoMass (F : Shape → ℂ) (S T : Multiset Shape) :=
  ((joinShapes (S.filter fun s => size s = 1) (T.filter fun t => size t = 1)).map F).sum

private theorem join_nil_left (S : Multiset Shape) : joinShapes {[]} S = S := by
  simp [joinShapes]

private theorem join_nil_right (S : Multiset Shape) : joinShapes S {[]} = S := by
  simp [joinShapes]
  exact (Multiset.bind_singleton S id).trans (Multiset.map_id S)

private theorem size_cat (s t : Shape) : size (s ++ t) = size s + size t := by
  simp [size]

private theorem mass_filter_two {F : Shape → ℂ} (hF : ∀ s, size s ≠ 2 → F s = 0)
    (S : Multiset Shape) : oneMass F S = oneMass F (S.filter fun s => size s = 2) := by
  unfold oneMass
  induction S using Multiset.induction_on with
  | empty => rfl
  | cons s S ih =>
    by_cases hs : size s = 2
    · simp [hs, ih]
    · simp [hs, hF s hs, ih]

/-- If both slots change, degree two forces degree one in each slot. -/
theorem oneMass_join_of_pos {F : Shape → ℂ} (hF : ∀ s, size s ≠ 2 → F s = 0)
    {S T : Multiset Shape} (hS : ∀ s ∈ S, 0 < size s) (hT : ∀ t ∈ T, 0 < size t) :
    oneMass F (joinShapes S T) = twoMass F S T := by
  rw [mass_filter_two hF]
  change oneMass F _ = oneMass F _
  apply congrArg (oneMass F)
  rw [joinShapes, Multiset.filter_bind, joinShapes, Multiset.bind_filter]
  refine Multiset.bind_congr fun s hs => ?_
  rw [Multiset.filter_map]
  by_cases h : size s = 1
  · rw [ite_eq_left h]
    refine congrArg (Multiset.map _) (Multiset.filter_congr fun t _ => ?_)
    change size (s ++ t) = 2 ↔ size t = 1
    rw [size_cat, h]
    omega
  · rw [ite_eq_right h, Multiset.filter_eq_nil.mpr ?_, Multiset.map_zero]
    intro t ht
    change size (s ++ t) ≠ 2
    rw [size_cat]
    have := hS s hs
    have := hT t ht
    omega

variable {k : ℕ} {ι : Type} [DecidableEq ι]

private theorem skip_diagonal (S : Fin k → Multiset Shape) (x y : Fin k → ι)
    (hd : ∀ i, x i = y i → S i = {[]}) (l : List (Fin k)) :
    (l.map S).foldr joinShapes {[]} =
      ((l.filter fun i => decide (x i ≠ y i)).map S).foldr joinShapes {[]} := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : x i = y i
    · simp [h, hd i h, join_nil_left, ih]
    · simp [h, ih]

private theorem fold_size_lower {S : Fin k → Multiset Shape} {l : List (Fin k)}
    (hp : ∀ i ∈ l, ∀ s ∈ S i, 0 < size s) {s : Shape}
    (hs : s ∈ (l.map S).foldr joinShapes {[]}) : l.length ≤ size s := by
  induction l generalizing s with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, mem_joinShapes] at hs
    obtain ⟨u, hu, v, hv, rfl⟩ := hs
    have hu' := hp i List.mem_cons_self u hu
    have hv' := ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) hv
    rw [List.length_cons, size_cat]
    omega

private theorem mass_of_changing_slots (F : Shape → ℂ) (hF : ∀ s, size s ≠ 2 → F s = 0)
    (S : Fin k → Multiset Shape) (l : List (Fin k)) (hl : l.Pairwise (· < ·))
    (hp : ∀ i ∈ l, ∀ s ∈ S i, 0 < size s) :
    oneMass F ((l.map S).foldr joinShapes {[]}) =
      (∑ i, if l = [i] then oneMass F (S i) else 0) +
      ∑ i, ∑ j with i < j, if l = [i,j] then twoMass F (S i) (S j) else 0 := by
  match l with
  | [] => simp [oneMass, hF [] (by simp [size])]
  | [i] => simp [join_nil_right]
  | [i,j] =>
    have hij := (List.pairwise_cons.mp hl).1 j (by simp)
    have hsum : (∑ a, ∑ b with a < b, if [i,j] = [a,b] then twoMass F (S a) (S b) else 0) =
        twoMass F (S i) (S j) := by
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp [hij]
      · intro a _ ha
        simp [Ne.symm ha]
    rw [hsum]
    simpa [join_nil_right] using oneMass_join_of_pos hF (hp i (by simp)) (hp j (by simp))
  | i :: j :: u :: l =>
    have hz : oneMass F (((i :: j :: u :: l).map S).foldr joinShapes {[]}) = 0 := by
      apply Multiset.sum_eq_zero
      intro z hz
      obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hz
      have := fold_size_lower hp hs
      simp only [List.length_cons] at this
      exact hF s (by omega)
    rw [hz]
    simp

/-- The diagonal factors test every slot outside the proposed list.
On the list itself the coefficient already vanishes at a diagonal slot. -/
private theorem select_slots {x y : Fin k → ι} {l : List (Fin k)}
    (hl : l.Pairwise (· < ·)) (hm : ∀ i, i ∈ l ↔ x i ≠ y i)
    (a : List (Fin k)) (ha : a.Pairwise (· < ·)) (s : Finset (Fin k))
    (hs : ∀ i, i ∈ s ↔ i ∉ a) (z : ℂ) (hz : ∀ i ∈ a, x i = y i → z = 0) :
    z * (∏ i ∈ s, if x i = y i then (1 : ℂ) else 0) = if l = a then z else 0 := by
  by_cases h : z = 0
  · simp [h]
  have he : (∀ i ∈ s, x i = y i) ↔ l = a := by
    constructor
    · intro he
      refine hl.eq_of_mem_iff ha fun i => ?_
      rw [hm]
      exact ⟨fun hn => by_contra fun hi => hn (he i ((hs i).mpr hi)),
        fun hi heq => h (hz i hi heq)⟩
    · intro he i hi
      by_contra hn
      exact (hs i).mp hi (he ▸ (hm i).mpr hn)
  simp only [Finset.prod_boole, he, mul_ite, mul_one, mul_zero]

/-- Exact single-slot and ordered two-slot contributions to a simultaneous
step. Only the diagonal and well-formedness of the individual programs
are needed; the index type of a program need not be finite. -/
theorem oneMass_together (M : Fin k → Program ι) (x y : Fin k → ι)
    (hε : ∀ i a b, [] ∈ M i a b ↔ a = b) (hdiag : ∀ i a, M i a a = {[]})
    (hv : ∀ i a b s, s ∈ M i a b → WellFormed s)
    (F : Shape → ℂ) (hF : ∀ s, size s ≠ 2 → F s = 0) :
    oneMass F (together M x y) =
      (∑ i, oneMass F (M i (x i) (y i)) *
        ∏ j ∈ univ.erase i, if x j = y j then (1 : ℂ) else 0) +
      ∑ i, ∑ j with i < j, twoMass F (M i (x i) (y i)) (M j (x j) (y j)) *
        ∏ u ∈ (univ.erase i).erase j, if x u = y u then (1 : ℂ) else 0 := by
  let S := fun i => M i (x i) (y i)
  let l := (List.finRange k).filter fun i => decide (x i ≠ y i)
  have hl : l.Pairwise (· < ·) := (List.sortedLT_finRange k).pairwise.sublist List.filter_sublist
  have hm (i : Fin k) : i ∈ l ↔ x i ≠ y i := by simp [l]
  have hd (i : Fin k) (he : x i = y i) : S i = {[]} := by
    unfold S
    rw [he, hdiag]
  have hp : ∀ i ∈ l, ∀ s ∈ S i, 0 < size s := by
    intro i hi s hs
    have hn : s ≠ [] := fun he => (hm i).mp hi ((hε i _ _).mp (he ▸ hs))
    exact (List.length_pos_iff.mpr hn).trans_le (length_le_size (hv i _ _ _ hs))
  have ht : together M x y = (l.map S).foldr joinShapes {[]} := by
    rw [together, List.ofFn_eq_map]
    exact skip_diagonal S x y hd _
  rw [ht, mass_of_changing_slots F hF S l hl hp]
  symm
  refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_)
    (sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_)
  · refine select_slots hl hm [i] (by simp) _ (by simp) (oneMass F (S i)) ?_
    intro u hu he
    obtain rfl := List.mem_singleton.mp hu
    simp [hd u he, oneMass, hF [] (by simp [size])]
  · have hij := (mem_filter.mp hj).2
    refine select_slots hl hm [i,j] (by simp [hij]) _ (by simp [and_comm])
      (twoMass F (S i) (S j)) ?_
    intro u hu he
    rcases List.mem_cons.mp hu with rfl | hu
    · simp [hd u he, twoMass, Multiset.filter_singleton, size, joinShapes]
    · obtain rfl := List.mem_singleton.mp hu
      simp [hd u he, twoMass, Multiset.filter_singleton, size, joinShapes]

end Hubbard.RingSeries
