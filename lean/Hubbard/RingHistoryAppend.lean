module

public import Hubbard.RingColumn

/-! # Concatenation of independent time-labelled rows -/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Line RingPlace Finset

variable {k l P : ℕ}

def visits (v : Fin k → Piece) (g : Fin k → Fin P) (b : Fin P) : Shape :=
  ((List.ofFn (fun i => (v i,g i))).filter fun a => a.2 = b).map Prod.fst

theorem visits_column (s : Shape) (g : Fin s.length → Fin P) :
    visits s.get g = column s g := by
  funext b
  have he : (group g b).sort (· ≤ ·) =
      (List.finRange s.length).filter (fun i => decide (g i = b)) := by
    rw [← Fin.sort_univ]
    apply (group g b).sortedLT_sort.pairwise.eq_of_mem_iff
      (univ.sortedLT_sort.pairwise.sublist List.filter_sublist)
    simp
  rw [column,he,visits,List.ofFn_eq_map,List.filter_map,List.map_map]
  rfl

theorem visits_append (v : Fin k → Piece) (u : Fin l → Piece)
    (g : Fin k → Fin P) (h : Fin l → Fin P) (b : Fin P) :
    visits (Fin.append v u) (Fin.append g h) b = visits v g b ++ visits u h b := by
  rw [visits,List.ofFn_add]
  simp only [Fin.append_left',Fin.append_right,List.filter_append,List.map_append]
  rfl

open Classical in
def allVisits (P : ℕ) (v : Fin k → Piece) : Multiset (History P) :=
  (univ.filter fun g : Fin k → Fin P => Ordered (fun i => (v i).row) g).val.map (visits v)

theorem histories_ofFn (v : Fin k → Piece) :
    histories P (List.ofFn v) = allVisits P v := by
  have he (s : Shape) : histories P s = allVisits P s.get := by
    simp only [histories,allVisits,visits_column]
    rfl
  rw [he]
  generalize hh : List.ofFn v = s
  have hs : s.length = k := by rw [← hh,List.length_ofFn]
  let e := finCongr hs
  have hv : s.get = v ∘ e := by
    ext i
    rw [List.get_eq_getElem,Function.comp_apply]
    rw [List.getElem_of_eq hh.symm,List.getElem_ofFn]
    rfl
  rw [hv]
  exact (show ∀ (l : ℕ) (h : l = k),
    allVisits P (v ∘ finCongr h) = allVisits P v by rintro _ rfl; rfl) _ hs

theorem ordered_append (v : Fin k → Piece) (u : Fin l → Piece)
    (g : Fin k → Fin P) (h : Fin l → Fin P)
    (hd : ∀ i j, (v i).row ≠ (u j).row) :
    Ordered (fun i => (Fin.append v u i).row) (Fin.append g h) ↔
      Ordered (fun i => (v i).row) g ∧ Ordered (fun j => (u j).row) h := by
  constructor
  · intro ho
    constructor
    · intro i j hij he
      have hh := ho (Fin.castAdd l i) (Fin.castAdd l j) hij
      simpa only [Fin.append_left] using hh (by simpa only [Fin.append_left] using he)
    · intro i j hij he
      have hh := ho (Fin.natAdd k i) (Fin.natAdd k j) (by simpa using hij)
      simpa only [Fin.append_right] using hh (by simpa only [Fin.append_right] using he)
  · rintro ⟨hg,hh⟩ i j hij he
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right] at he ⊢
    · exact hg _ _ hij he
    · exact (hd _ _ he).elim
    · exact (hd _ _ he.symm).elim
    · exact hh _ _ (by simpa using hij) he

theorem map_eq_sum {α β : Type*} (s : Finset α) (f : α → β) :
    s.val.map f = ∑ i ∈ s, ({f i} : Multiset β) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [insert_val_of_notMem ha,Multiset.map_cons,sum_insert ha,← ih,
      Multiset.singleton_add]

theorem pile_finsets {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → History P) (g : β → History P) :
    pile (s.val.map f) (t.val.map g) =
      ∑ i ∈ s, ∑ j ∈ t, ({fun b => f i b ++ g j b} : Multiset (History P)) := by
  rw [pile,Multiset.bind_map]
  simp only [Multiset.map_map,Function.comp_def]
  have h (S : Finset α) (F : α → Multiset (History P)) : S.val.bind F = ∑ i ∈ S, F i := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [insert_val_of_notMem ha,Multiset.cons_bind,ih,sum_insert ha]
  rw [h]
  exact sum_congr rfl fun i _ => map_eq_sum t _

theorem allVisits_append (v : Fin k → Piece) (u : Fin l → Piece)
    (hd : ∀ i j, (v i).row ≠ (u j).row) :
    allVisits P (Fin.append v u) = pile (allVisits P v) (allVisits P u) := by
  classical
  rw [allVisits,allVisits,allVisits,pile_finsets,map_eq_sum,← sum_product']
  symm
  refine sum_equiv (Fin.appendEquiv k l) ?_ ?_
  · intro gh
    change _ ↔ Fin.append gh.1 gh.2 ∈ _
    simp only [mem_product,mem_filter,mem_univ,true_and,ordered_append _ _ _ _ hd]
  · intro gh _
    exact congrArg (fun a => ({a} : Multiset (History P)))
      (funext fun b => (visits_append v u gh.1 gh.2 b).symm)

theorem histories_append (P : ℕ) (s t : Shape)
    (hd : ∀ v ∈ s, ∀ u ∈ t, v.row ≠ u.row) :
    histories P (s++t) = pile (histories P s) (histories P t) := by
  have h := allVisits_append (P := P) s.get t.get
    (fun i j => hd _ (List.get_mem s i) _ (List.get_mem t j))
  rw [← histories_ofFn,← histories_ofFn,← histories_ofFn,List.ofFn_add] at h
  simpa only [Fin.append_left',Fin.append_right,List.ofFn_get] using h

theorem byTime_join (P : ℕ) (S T : Multiset Shape)
    (hd : ∀ s ∈ S, ∀ t ∈ T, ∀ v ∈ s, ∀ u ∈ t, v.row ≠ u.row) :
    byTime P (joinShapes S T) = pile (byTime P S) (byTime P T) := by
  rw [byTime,joinShapes,Multiset.bind_assoc,pile,byTime,byTime,Multiset.bind_assoc]
  refine Multiset.bind_congr fun s hs => ?_
  rw [Multiset.bind_map]
  have h (t : Shape) (ht : t ∈ T) := histories_append P s t (hd s hs t ht)
  rw [Multiset.bind_congr h]
  simp only [pile,Multiset.map_bind]
  exact Multiset.bind_bind .. 

end Hubbard.RingSeries
