module

public import Hubbard.RingPlaceSum

/-! # A change of variables from letter positions to anchors and offsets -/

@[expose] public section
noncomputable section
open scoped Fin.CommRing
namespace Hubbard.Line.RingPlace
open Finset RingMixed

variable {k p n : ℕ} [NeZero n] {q : Fin k → ℕ} {g : Fin k → Fin p}

def group (g : Fin k → Fin p) (b : Fin p) : Finset (Fin k) := univ.filter (g · = b)

@[simp] theorem mem_group {b : Fin p} {i : Fin k} : i ∈ group g b ↔ g i = b := by
  simp [group]

theorem alternatives (hq : ∀ i, 0 < q i) (hg : ∀ b, ∑ i ∈ group g b, q i = 2) (b : Fin p) :
    (∃ i, group g b = {i} ∧ q i = 2) ∨
      (∃ i j, i < j ∧ group g b = {i,j} ∧ q i = 1 ∧ q j = 1) := by
  have hm := hg b
  have he : (group g b).Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hm
    contradiction
  have hc : (group g b).card ≤ 2 := by
    rw [← hm]
    simpa using (sum_le_sum (s := group g b) (f := fun _ => 1) (g := q) fun i _ => hq i)
  have hp := card_pos.mpr he
  rcases hc.eq_or_lt with h|h
  · right
    obtain ⟨i,j,hij,hg'⟩ := card_eq_two.mp h
    rw [hg',sum_insert (by simp [hij]),sum_singleton] at hm
    have := hq i
    have := hq j
    rcases hij.lt_or_gt with hi|hi
    · exact ⟨i,j,hi,hg',by omega⟩
    · exact ⟨j,i,hi,hg'.trans (pair_comm ..),by omega⟩
  · obtain ⟨i,hi⟩ := card_eq_one.mp (show (group g b).card = 1 by omega)
    rw [hi,sum_singleton] at hm
    exact .inl ⟨i,hi,hm⟩

theorem singleton_pos {b : Fin p} {i : Fin k} (hb : group g b = {i})
    (r x : Fin p → Fin (2*n)) : positions g r x i = x b := by
  have hi : g i = b := mem_group.mp (by rw [hb]; simp)
  have h : ¬ Later g i := by
    rintro ⟨j,hj,h⟩
    have hm := mem_group.mpr (h.trans hi)
    rw [hb,mem_singleton] at hm
    exact hj.ne hm
  rw [positions,off,ite_eq_right h,Int.cast_zero,add_zero,hi]

theorem pair_pos {b : Fin p} {i j : Fin k} (hij : i < j) (hb : group g b = {i,j})
    (r x : Fin p → Fin (2*n)) :
    positions g r x i = x b ∧ positions g r x j = x b + r b := by
  have hi : g i = b := mem_group.mp (by rw [hb]; simp)
  have hj : g j = b := mem_group.mp (by rw [hb]; simp)
  have h : ¬ Later g i := by
    rintro ⟨l,hl,h⟩
    have hm := mem_group.mpr (h.trans hi)
    rw [hb,mem_insert,mem_singleton] at hm
    exact hm.elim hl.ne (hl.trans hij).ne
  have h' : Later g j := ⟨i,hij,hi.trans hj.symm⟩
  simp only [positions,off,ite_eq_right h,ite_eq_left h',cast_coord,Int.cast_zero,add_zero,hi,hj,
    and_self]

def valid (g : Fin k → Fin p) (r : Fin p → Fin (2*n)) :=
  ∀ b, (group g b).card = 1 → r b = 0

theorem positions_unique (hq : ∀ i, 0 < q i) (hg : ∀ b, ∑ i ∈ group g b, q i = 2)
    {r r' x x' : Fin p → Fin (2*n)} (hr : valid g r) (hr' : valid g r')
    (h : positions g r x = positions g r' x') : r = r' ∧ x = x' := by
  have he (b : Fin p) : r b = r' b ∧ x b = x' b := by
    rcases alternatives hq hg b with ⟨i,hi,_⟩|⟨i,j,hij,hb,_,_⟩
    · have hc : (group g b).card = 1 := by rw [hi,card_singleton]
      exact ⟨(hr b hc).trans (hr' b hc).symm,
        (singleton_pos hi r x).symm.trans ((congrFun h i).trans (singleton_pos hi r' x'))⟩
    have h₁ := pair_pos hij hb r x
    have h₂ := pair_pos hij hb r' x'
    rw [h] at h₁
    have hx := h₁.1.symm.trans h₂.1
    have ht := h₁.2.symm.trans h₂.2
    rw [hx] at ht
    exact ⟨add_left_cancel ht,hx⟩
  exact ⟨funext fun b => (he b).1,funext fun b => (he b).2⟩

theorem positions_surjective (hq : ∀ i, 0 < q i) (hg : ∀ b, ∑ i ∈ group g b, q i = 2)
    (f : Fin k → Fin (2*n)) :
    ∃ r x, valid g r ∧ positions g r x = f := by
  have he (b : Fin p) : ∃ u v : Fin (2*n), ((group g b).card = 1 → u = 0) ∧
      ∀ i ∈ group g b, positions g (fun _ => u) (fun _ => v) i = f i := by
    rcases alternatives hq hg b with ⟨i,hi,_⟩|⟨i,j,hij,hb,_,_⟩
    · refine ⟨0,f i,fun _ => rfl,?_⟩
      intro l hl
      rw [hi,mem_singleton] at hl
      subst l
      exact singleton_pos hi _ _
    refine ⟨f j-f i,f i,by simp [hb,hij.ne],?_⟩
    have hh := pair_pos hij hb (fun _ => f j-f i) (fun _ => f i)
    intro l hl
    rw [hb,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact hh.1
    · exact hh.2.trans (add_sub_cancel ..)
  choose r x hr hx using he
  refine ⟨r,x,hr,funext fun i => ?_⟩
  exact hx (g i) i (mem_group.mpr rfl)

open Classical in
/-- A singleton contributes an anchor and a zero displacement. -/
theorem positions_sum {V : Type*} [AddCommMonoid V] (hq : ∀ i, 0 < q i)
    (hg : ∀ b, ∑ i ∈ group g b, q i = 2) (F : (Fin k → Fin (2*n)) → V) :
    ∑ f, F f =
      ∑ r : Fin p → Fin (2*n), if valid g r then ∑ x, F (positions g r x) else 0 := by
  rw [← sum_filter,← sum_product']
  symm
  refine sum_bij (fun rx _ => positions g rx.1 rx.2) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb h
    have he := positions_unique hq hg (mem_filter.mp (mem_product.mp ha).1).2
      (mem_filter.mp (mem_product.mp hb).1).2 h
    exact Prod.ext he.1 he.2
  · intro f _
    obtain ⟨r,x,hr,hx⟩ := positions_surjective hq hg f
    exact ⟨(r,x),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hr⟩,mem_univ _⟩,hx⟩

end Hubbard.Line.RingPlace
