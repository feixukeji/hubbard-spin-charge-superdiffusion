module

public import Hubbard.RingSpinRun
public import Hubbard.RingLayers

/-!
# Tensor indices of the polynomial moments

A trace slot begins at degree zero and ends at the requested degree with
the same auxiliary index. A scalar slot begins with the fixed auxiliary
index zero. This prevents any extra multiplicity from the identity acting
on its two-dimensional auxiliary space.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Finset

abbrev Slots := List (Option ℕ)

def slots (s : List ℕ) (u : ℕ) : Slots := List.replicate u none ++ s.map some

def requested (a : Option ℕ) := a.getD 1

def starts (s : Slots) : Finset (Fin s.length → Fin 2) :=
  univ.filter fun x => ∀ i, s.get i = none → x i = 0

def programs (K : ℕ) (s : Slots) (i : Fin s.length) :=
  counter K (s.get i).isNone (s.length - (i.val+1))

def initial (K : ℕ) {s : Slots} (x : Fin s.length → Fin 2) (i : Fin s.length) : Level K :=
  (0,x i)

def finalIndex (K : ℕ) (s : Slots) (x : Fin s.length → Fin 2) (i : Fin s.length) :=
  readLevel K (requested (s.get i)) (x i)

def frame (K P : ℕ) (s : Slots) : Multiset (History P) :=
  each (starts s) fun x =>
    runs (together (programs K s)) (initial K (s := s) x) (finalIndex K s x) P

def axisStarts (a : Option ℕ) : Finset (Fin 2) := if a = none then {0} else univ

theorem starts_le (s : Slots) : (starts s).card ≤ 2^s.length := by
  simpa [Fintype.card_fun] using card_le_univ (starts s)

theorem starts_cons (a : Option ℕ) (s : Slots) (i : Fin 2) (x : Fin s.length → Fin 2) :
    Fin.cons i x ∈ starts (a::s) ↔ i ∈ axisStarts a ∧ x ∈ starts s := by
  have hi : i ∈ axisStarts a ↔ (a = none → i = 0) := by cases a <;> simp [axisStarts]
  rw [hi,starts,mem_filter,starts,mem_filter]
  simp only [mem_univ,true_and]
  constructor
  · intro h
    exact ⟨h 0,fun j hj => (Fin.cons_succ ..).symm.trans (h j.succ hj)⟩
  · rintro ⟨h,hx⟩ j hj
    cases j using Fin.cases with
    | zero => exact h hj
    | succ j => rw [Fin.cons_succ]; exact hx j hj

theorem each_starts {V : Type*} (a : Option ℕ) (s : Slots)
    (F : (Fin (a::s).length → Fin 2) → Multiset V) :
    each (starts (a::s)) F =
      each (axisStarts a) fun i => each (starts s) fun x => F (Fin.cons i x) := by
  simp only [each_eq_sum]
  rw [← sum_product']
  symm
  refine sum_equiv (Fin.consEquiv (fun _ : Fin (s.length+1) => Fin 2)) ?_ (fun _ _ => rfl)
  exact fun z => (mem_product.trans (starts_cons a s z.1 z.2).symm)

theorem pile_sum_left {P : ℕ} {α : Type*} (s : Finset α) (F : α → Multiset (History P))
    (Y : Multiset (History P)) :
    pile (∑ i ∈ s, F i) Y = ∑ i ∈ s, pile (F i) Y := by rw [pile,PathTimes.bind_sum]; rfl

theorem pile_sum_right {P : ℕ} {α : Type*} (s : Finset α) (X : Multiset (History P))
    (F : α → Multiset (History P)) :
    pile X (∑ i ∈ s, F i) = ∑ i ∈ s, pile X (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pile]
  | insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha,← ih]
    simp only [pile,Multiset.map_add,Multiset.bind_add]

def slotRuns (K P r : ℕ) (a : Option ℕ) (i : Fin 2) : Multiset (History P) :=
  runs (counter K a.isNone r) (0,i) (readLevel K (requested a) i) P

theorem frame_nil (K P : ℕ) : frame K P [] = {fun _ => []} := by
  simp only [frame,each_eq_sum,runs_together,layers]
  simp [starts]

theorem frame_cons (K P : ℕ) (a : Option ℕ) (s : Slots) :
    frame K P (a::s) =
      pile (each (axisStarts a) (slotRuns K P s.length a)) (frame K P s) := by
  rw [frame,each_starts,frame]
  simp only [each_eq_sum]
  rw [pile_sum_left]
  refine sum_congr rfl fun i _ => ?_
  rw [pile_sum_right]
  refine sum_congr rfl fun x _ => ?_
  rw [runs_together,runs_together]
  unfold layers
  erw [List.ofFn_succ]
  rw [List.foldr_cons]
  simp only [programs,initial,finalIndex,slotRuns,List.length_cons,Fin.val_zero,
    Fin.val_succ,Nat.add_sub_add_right,Nat.add_sub_cancel,Fin.cons_zero,Fin.cons_succ,
    List.get_cons_zero]
  rfl

theorem slotRuns_trace {k K : ℕ} (h : k ≤ K) (P r : ℕ) (i : Fin 2) :
    slotRuns K P r (some k) i = pathTimes r k i i P := by
  rw [slotRuns,show (some k).isNone = false by rfl,runs_trace _ _ _ (Fin.zero_le _)]
  simp [requested,readLevel,min_eq_left h]

theorem slotRuns_spin {K : ℕ} (h : 1 ≤ K) (P r : ℕ) :
    slotRuns K P r none 0 = histories P [spinPiece r] := by
  apply runs_spin
  · simp [readLevel,requested,min_eq_left h]
  · rfl

theorem frame_trace {K : ℕ} (P : ℕ) (s : List ℕ) (h : ∀ k ∈ s, k ≤ K) :
    frame K P (s.map some) = timeProduct P s := by
  induction s with
  | nil => exact frame_nil _ _
  | cons k s ih =>
    obtain ⟨hk,hs⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons,frame_cons,ih hs,timeProduct,List.length_map]
    congr 1
    rw [axisStarts,ite_eq_right (by simp),timeTraces]
    exact Multiset.bind_congr fun i _ => slotRuns_trace hk P _ i

theorem frame_eq {K : ℕ} (hK : 1 ≤ K) (P : ℕ) (s : List ℕ) (u : ℕ)
    (h : ∀ k ∈ s, k ≤ K) : frame K P (slots s u) = timeShapes P s u := by
  induction u with
  | zero => exact frame_trace P s h
  | succ u ih =>
    have hs : slots s (u+1) = none :: slots s u := by simp [slots,List.replicate_succ]
    have hl : (slots s u).length = s.length+u := by simp [slots,add_comm]
    rw [hs,frame_cons,ih,hl,axisStarts,ite_eq_left rfl,each_eq_sum,sum_singleton,slotRuns_spin hK,
      timeShapes]

end Hubbard.RingSeries
