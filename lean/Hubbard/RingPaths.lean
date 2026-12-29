module

public import Hubbard.RingShapeStep
public import Mathlib.Data.Multiset.Bind

/-! # Enumerating auxiliary indices and widths without position variables -/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Finset

def each {α β : Type*} (s : Finset α) (f : α → Multiset β) := s.val.bind f

@[simp] theorem mem_each {α β : Type*} {s : Finset α} {f : α → Multiset β} {x : β} :
    x ∈ each s f ↔ ∃ i ∈ s, x ∈ f i := Multiset.mem_bind

theorem total_each {α β R : Type*} [AddCommMonoid R] (s : Finset α)
    (f : α → Multiset β) (v : β → R) :
    ((each s f).map v).sum = ∑ i ∈ s, ((f i).map v).sum := by
  rw [each,Multiset.map_bind,Multiset.sum_bind]; rfl

theorem card_each {α β : Type*} (s : Finset α) (f : α → Multiset β) :
    (each s f).card = ∑ i ∈ s, (f i).card := by
  rw [each,Multiset.card_bind]; rfl

/-- Physical words for one auxiliary path with prescribed endpoints. -/
def paths (r k : ℕ) (i j : Fin 2) : Multiset Shape :=
  if k = 0 then (if i = j then {[]} else 0) else
  each (Icc 1 (min k 3)) fun d =>
    if _h : 0 < d ∧ d ≤ k then
      each (Icc 1 d) fun w => each univ fun u =>
        (paths r (k-d) u j).map (List.cons (entryPiece r w d i u))
    else 0
termination_by k
decreasing_by omega

def traces (r k : ℕ) := each univ (fun i => paths r k i i)

theorem paths_zero (r : ℕ) (i j : Fin 2) :
    paths r 0 i j = if i = j then {[]} else 0 := by rw [paths,ite_eq_left rfl]

theorem paths_step (r : ℕ) {k : ℕ} (hk : 0 < k) (i j : Fin 2) :
    paths r k i j = each (Icc 1 (min k 3)) fun d =>
      each (Icc 1 d) fun w => each univ fun u =>
        (paths r (k-d) u j).map (List.cons (entryPiece r w d i u)) := by
  rw [paths,ite_eq_right hk.ne']
  apply Multiset.bind_congr
  intro d hd
  have hd' := mem_Icc.mp (show d ∈ Icc 1 (min k 3) from hd)
  rw [dite_eq_left (by omega)]

theorem path_info (r k : ℕ) (i j : Fin 2) {s : Shape} (hs : s ∈ paths r k i j) :
    WellFormed s ∧ AtRow s r ∧ size s = k := by
  induction k using Nat.strong_induction_on generalizing i s with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [paths_zero] at hs
      split at hs
      · rw [Multiset.mem_singleton] at hs
        subst s; simp [WellFormed,AtRow,size]
      · simp at hs
    rw [paths_step r hk] at hs
    simp only [mem_each,Multiset.mem_map,mem_Icc] at hs
    obtain ⟨d,hd,w,hw,u,_,t,ht,rfl⟩ := hs
    obtain ⟨hv,hr,hd'⟩ := ih (k-d) (by omega) u ht
    refine ⟨List.forall_mem_cons.mpr ⟨?_,hv⟩,List.forall_mem_cons.mpr ⟨rfl,hr⟩,?_⟩
    · exact ⟨hd.1,(le_min_iff.mp hd.2).2,hw.1,hw.2,fun he => nomatch he⟩
    · change d + size t = k
      omega

theorem path_count (r k : ℕ) (i j : Fin 2) :
    (paths r k i j).card ≤ 200^k := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [paths_zero]; split <;> simp
    rw [paths_step r hk,card_each]
    have h (d : ℕ) (hd : d ∈ Icc 1 (min k 3)) :
        (each (Icc 1 d) fun w => each univ fun u =>
          (paths r (k-d) u j).map (List.cons (entryPiece r w d i u))).card ≤ 6 * 200^(k-1) := by
      rw [mem_Icc] at hd
      simp only [card_each,Multiset.card_map]
      have hm (w : ℕ) (_ : w ∈ Icc 1 d) : ∑ u, (paths r (k-d) u j).card ≤ 2 * 200^(k-1) := by
        refine (sum_le_sum fun u _ => (ih (k-d) (by omega) u).trans
          (pow_le_pow_right₀ (by decide : 1 ≤ (200:ℕ)) (by omega : k-d ≤ k-1))).trans_eq ?_
        simp
      refine (sum_le_sum hm).trans ?_
      rw [sum_const,smul_eq_mul,Nat.card_Icc,← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    refine (sum_le_sum h).trans ?_
    rw [sum_const,smul_eq_mul,Nat.card_Icc,← mul_assoc]
    conv_rhs => rw [← Nat.sub_add_cancel hk,pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)

def joinShapes (S T : Multiset Shape) : Multiset Shape :=
  S.bind fun s => T.map (s ++ ·)

@[simp] theorem mem_joinShapes {s : Shape} {S T : Multiset Shape} :
    s ∈ joinShapes S T ↔ ∃ u ∈ S, ∃ v ∈ T, u++v = s := by
  simp only [joinShapes,Multiset.mem_bind,Multiset.mem_map]

theorem card_joinShapes (S T : Multiset Shape) :
    (joinShapes S T).card = S.card * T.card := by
  induction S using Multiset.induction_on with
  | empty => simp [joinShapes]
  | cons s S ih =>
    unfold joinShapes at *
    rw [Multiset.cons_bind,Multiset.card_add,Multiset.card_map,ih,Multiset.card_cons,add_mul,one_mul,
      add_comm]

def traceShapes : List ℕ → Multiset Shape
  | [] => {[]}
  | k::s => joinShapes (traces s.length k) (traceShapes s)

def shapes (s : List ℕ) : ℕ → Multiset Shape
  | 0 => traceShapes s
  | u+1 => (shapes s u).map (List.cons (spinPiece (s.length+u)))

theorem info_append {x y : Shape} {r k d : ℕ}
    (hx : WellFormed x ∧ AtRow x r ∧ size x = k)
    (hy : WellFormed y ∧ Below y r ∧ size y = d) :
    WellFormed (x++y) ∧ Below (x++y) (r+1) ∧ size (x++y) = k+d := by
  refine ⟨?_,?_,?_⟩
  · intro a ha
    exact (List.mem_append.mp ha).elim (hx.1 a) (hy.1 a)
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · rw [hx.2.1 a h]; omega
    exact (hy.2.1 a h).trans (Nat.lt_succ_self _)
  · rw [← hx.2.2,← hy.2.2,size,List.map_append,List.sum_append]
    rfl

theorem trace_info (s : List ℕ) {x : Shape} (hx : x ∈ traceShapes s) :
    WellFormed x ∧ Below x s.length ∧ size x = s.sum := by
  induction s generalizing x with
  | nil =>
    simp only [traceShapes,Multiset.mem_singleton] at hx
    subst x
    simp [WellFormed,Below,size]
  | cons k s ih =>
    rw [traceShapes,mem_joinShapes] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := hx
    obtain ⟨i,_,hi⟩ := mem_each.mp hu
    exact info_append (path_info _ _ i i hi) (ih hv)

theorem shape_info (s : List ℕ) (u : ℕ) {x : Shape} (hx : x ∈ shapes s u) :
    WellFormed x ∧ Below x (s.length+u) ∧ size x = u+s.sum := by
  induction u generalizing x with
  | zero =>
    rw [zero_add]
    exact trace_info _ hx
  | succ u ih =>
    rw [shapes,Multiset.mem_map] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    have h : WellFormed [spinPiece (s.length+u)] ∧ AtRow [spinPiece (s.length+u)] (s.length+u) ∧
        size [spinPiece (s.length+u)] = 1 := by
      simp [spinPiece,WellFormed,Piece.Valid,AtRow,size]
    rw [show u+1+s.sum = 1+(u+s.sum) by omega]
    exact info_append h (ih hy)

theorem shapes_count (s : List ℕ) (u : ℕ) :
    (shapes s u).card ≤ 2^s.length * 200^s.sum := by
  induction u with
  | succ u ih => rwa [shapes,Multiset.card_map]
  | zero =>
    rw [shapes]
    induction s with
    | nil => simp [traceShapes]
    | cons k s ih =>
      have hc : (traces s.length k).card ≤ 2*200^k := by
        rw [traces,card_each]
        exact (sum_le_sum (fun i _ => path_count s.length k i i)).trans_eq (by simp)
      rw [traceShapes,card_joinShapes,List.length_cons,List.sum_cons,pow_succ',pow_add,
        mul_mul_mul_comm (2:ℕ)]
      exact Nat.mul_le_mul hc ih

end Hubbard.RingSeries
