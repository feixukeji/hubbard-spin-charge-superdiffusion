module

public import Hubbard.RingHistory

/-!
# The first time of a single-row history

On a single row the allowed assignments of times are monotone maps.
Either the first letter lies in column zero, or subtracting one from
every time removes an empty column. Both changes of indices are bijections
before mapping assignments to histories, so multiplicities are preserved.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries.PathTimes
open Line RingPlace Finset

section Sums
variable {α β γ : Type*}

theorem each_sum (s : Finset α) (f : α → Multiset β) : each s f = ∑ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [each]
  | insert a s ha ih =>
    unfold each at *
    rw [insert_val_of_notMem ha,Multiset.cons_bind,sum_insert ha,ih]

theorem map_sum (s : Finset α) (F : α → Multiset β) (g : β → γ) :
    (∑ a ∈ s, F a).map g = ∑ a ∈ s, (F a).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,Multiset.map_add,ih]

theorem bind_sum (s : Finset α) (F : α → Multiset β) (g : β → Multiset γ) :
    (∑ a ∈ s, F a).bind g = ∑ a ∈ s, (F a).bind g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha,sum_insert ha,Multiset.add_bind,ih]

end Sums

variable {m P r : ℕ}

open Classical in
def schedules (m P : ℕ) : Finset (Fin m → Fin P) := univ.filter Monotone

@[simp] theorem mem_schedules {g : Fin m → Fin P} :
    g ∈ schedules m P ↔ Monotone g := by simp [schedules]

def start (g : Fin m → Fin (P+1)) : Fin (m+1) → Fin (P+1) := Fin.cons 0 g

theorem schedules_split {M : Type*} [AddCommMonoid M]
    (F : (Fin (m+1) → Fin (P+1)) → M) :
    (∑ g ∈ schedules (m+1) (P+1), F g) =
      (∑ g ∈ schedules (m+1) P, F (fun i => (g i).succ)) +
      ∑ g ∈ schedules m (P+1), F (start g) := by
  rw [← sum_filter_add_sum_filter_not _ (fun g => g 0 = 0),add_comm]
  congr 1
  · symm
    refine sum_bij (fun g _ i => (g i).succ) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro g hg
      exact mem_filter.mpr ⟨mem_schedules.mpr (Fin.strictMono_succ.monotone.comp
        (mem_schedules.mp hg)),Fin.succ_ne_zero _⟩
    · intro g _ f _ h
      exact funext fun i => Fin.succ_injective _ (congrFun h i)
    · intro g hg
      obtain ⟨hg,h₀⟩ := mem_filter.mp hg
      have h := mem_schedules.mp hg
      have hn (i) : g i ≠ 0 := fun he =>
        h₀ (le_antisymm ((h (Fin.zero_le i)).trans_eq he) (Fin.zero_le _))
      choose f hf using fun i => Fin.exists_succ_eq_of_ne_zero (hn i)
      refine ⟨f,mem_schedules.mpr ?_,funext hf⟩
      intro i j hij
      rw [← Fin.succ_le_succ_iff,hf,hf]
      exact h hij
  · symm
    refine sum_bij (fun g _ => start g) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro g hg
      refine mem_filter.mpr ⟨mem_schedules.mpr ?_,rfl⟩
      intro i j hij
      cases i using Fin.cases with
      | zero => exact Fin.zero_le _
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (Fin.succ_ne_zero i (le_antisymm hij (Fin.zero_le _))).elim
        | succ j =>
          simp only [start,Fin.cons_succ]
          exact (mem_schedules.mp hg) (Fin.succ_le_succ_iff.mp hij)
    · intro g _ f _ he
      funext i
      simpa only [start,Fin.cons_succ] using congrFun he i.succ
    · intro g hg
      obtain ⟨hg,h₀⟩ := mem_filter.mp hg
      refine ⟨fun i => g i.succ,mem_schedules.mpr
        (fun i j h => (mem_schedules.mp hg) (Fin.succ_le_succ_iff.mpr h)),?_⟩
      funext i
      cases i using Fin.cases with
      | zero => exact h₀.symm
      | succ i => simp only [start,Fin.cons_succ]

theorem histories_sum {s : Shape} (hs : AtRow s r) (P : ℕ) :
    histories P s = ∑ g ∈ schedules s.length P, {column s g} := by
  classical
  have he : (univ.filter fun g : Fin s.length → Fin P => Ordered (rows s) g) =
      schedules s.length P := by
    ext g
    rw [mem_filter,mem_schedules]
    constructor
    · intro h i j hij
      rcases hij.eq_or_lt with rfl|hij
      · exact le_rfl
      exact h.2 i j hij ((hs _ (List.get_mem s i)).trans (hs _ (List.get_mem s j)).symm)
    · exact fun h => ⟨mem_univ _,fun _ _ hij _ => h hij.le⟩
  rw [histories,he,← each_sum,each,Multiset.bind_singleton]

theorem histories_nil (P : ℕ) : histories P [] = {fun _ => []} := by
  classical
  have ho (g : Fin 0 → Fin P) : Ordered (rows []) g := fun i => i.elim0
  have hc (g : Fin 0 → Fin P) : column [] g = fun _ => [] := by
    funext b
    simp [column,group]
  simp [histories,ho,hc]

theorem histories_zero_cons (v : Piece) (s : Shape) : histories 0 (v::s) = 0 := by
  have h : (univ : Finset (Fin (v::s).length → Fin 0)) = ∅ := by
    ext g
    exact (g 0).elim0
  rw [histories,h,filter_empty]
  rfl

/-- Prepend a letter within the first column, leaving all later times fixed. -/
def prepend (v : Piece) (h : History (P+1)) : History (P+1) :=
  Fin.cons (v :: h 0) (fun i => h i.succ)

theorem prepend_cons (v : Piece) (s : Shape) (h : History P) :
    prepend v (Fin.cons s h) = Fin.cons (v::s) h := by
  funext i
  cases i using Fin.cases <;> simp [prepend]

theorem column_delay (s : Shape) (g : Fin s.length → Fin P) :
    column s (fun i => (g i).succ) = Fin.cons [] (column s g) := by
  funext b
  cases b using Fin.cases with
  | zero =>
    have he : group (fun i => (g i).succ) 0 = ∅ := by ext i; simp [group]
    rw [Fin.cons_zero,column,he]
    simp
  | succ b =>
    have he : group (fun i => (g i).succ) b.succ = group g b := by ext i; simp [group]
    rw [Fin.cons_succ,column,he,column]

private theorem group_start (g : Fin m → Fin (P+1)) (b : Fin (P+1)) :
    group (start g) b = if b = 0 then insert 0 ((group g b).map (Fin.succEmb m))
      else (group g b).map (Fin.succEmb m) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    have hn : 0 ∉ (group g b).map (Fin.succEmb m) := by
      intro h
      obtain ⟨j,_,hj⟩ := mem_map.mp h
      exact Fin.succ_ne_zero _ hj
    rw [group,mem_filter,start,Fin.cons_zero]
    by_cases hb : b = 0
    · simp [hb]
    · rw [ite_eq_right hb]
      simp [hn,Ne.symm hb]
  | succ i =>
    have he : i.succ ∈ (group g b).map (Fin.succEmb m) ↔ i ∈ group g b :=
      mem_map' (Fin.succEmb m)
    rw [group,mem_filter,start,Fin.cons_succ]
    split <;> simp only [mem_insert,Fin.succ_ne_zero,false_or,he] <;>
      simp only [group,mem_filter,mem_univ,true_and]

theorem column_start (v : Piece) (s : Shape) (g : Fin s.length → Fin (P+1)) :
    column (v::s) (start g) = prepend v (column s g) := by
  have hmap (b : Fin (P+1)) :
      (((group g b).map (Fin.succEmb s.length)).sort (· ≤ ·)).map (v::s).get = column s g b := by
    rw [← Finset.map_sort (Fin.succEmb s.length) (group g b) (· ≤ ·) (· ≤ ·)
      (fun _ _ _ _ => Fin.succ_le_succ_iff.symm),List.map_map]
    rfl
  funext b
  cases b using Fin.cases with
  | zero =>
    have hn : 0 ∉ (group g 0).map (Fin.succEmb s.length) := by
      intro h
      obtain ⟨j,_,hj⟩ := mem_map.mp h
      exact Fin.succ_ne_zero _ hj
    rw [column,group_start,ite_eq_left rfl,prepend,Fin.cons_zero]
    erw [sort_insert (· ≤ ·) (fun i _ => Fin.zero_le i) hn,List.map_cons,hmap]
    rfl
  | succ b =>
    rw [column,group_start,ite_eq_right (Fin.succ_ne_zero _),prepend,Fin.cons_succ]
    exact hmap _

theorem histories_cons (P : ℕ) {v : Piece} {s : Shape} (hv : v.row = r) (hs : AtRow s r) :
    histories (P+1) (v::s) =
      (histories P (v::s)).map (Fin.cons []) + (histories (P+1) s).map (prepend v) := by
  have h : AtRow (v::s) r := List.forall_mem_cons.mpr ⟨hv,hs⟩
  rw [histories_sum h,histories_sum h,histories_sum hs,map_sum,map_sum]
  have he := schedules_split (m := s.length) (P := P) (fun g => ({column (v::s) g} :
    Multiset (History (P+1))))
  refine he.trans ?_
  simp only [Multiset.map_singleton,column_start]
  exact congrArg (· + _) (sum_congr rfl fun g _ =>
    congrArg (fun x => ({x} : Multiset (History (P+1)))) (column_delay (v::s) g))

end Hubbard.RingSeries.PathTimes
