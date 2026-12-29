module

public import Hubbard.RingHistory

/-! # Converting the labelled assignment sum to a sum of histories -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.RingSeries
open Line RingPlace RingMarked Finset
variable {P : ℕ} {s : Shape} (g : Fin s.length → Fin P)

theorem column_size (b : Fin P) :
    size (column s g b) = ∑ i ∈ group g b, degrees s i := by
  rw [size,column,List.map_map,← List.sum_toFinset _ ((group g b).sort_nodup (· ≤ ·)),
    Finset.sort_toFinset]
  rfl

theorem column_single {b : Fin P} {i : Fin s.length} (hi : group g b = {i}) :
    column s g b = [s.get i] := by simp [column,hi]

theorem column_pair {b : Fin P} {i j : Fin s.length} (hij : i < j)
    (hb : group g b = {i,j}) : column s g b = [s.get i,s.get j] := by
  rw [column,hb,sort_insert (· ≤ ·) (by simpa using hij.le) (by simp [hij.ne])]
  simp

variable (p : Model) (n : ℕ) [NeZero n]

theorem column_weight (hs : WellFormed s) (hg : g ∈ RingAssignment.good (degrees s) P)
    (b : Fin P) (c : Bool) :
    blockEntry p n c (column s g b) =
      RingPlace.weight p (rows s) (entries p n s) c (group g b) := by
  have hq (i) : 0 < degrees s i := (hs _ (List.get_mem s i)).1
  have h : ∀ b, ∑ i ∈ group g b, degrees s i = 2 := RingAssignment.mem_good.mp hg
  rw [blockEntry,ite_eq_left ((column_size g b).trans (h b))]
  rcases alternatives hq h b with ⟨i,hi,_⟩|⟨i,j,hij,hb,_,_⟩
  · rw [column_single g hi,hi,weight_singleton]
    rfl
  · rw [column_pair g hij hb,hb,weight_pair _ _ _ _ hij]
    rfl

theorem historyValue_eq (F : Bool → Shape → ℂ) (b : Bool) (x : History P) :
    historyValue F b x = ∑ a ∈ tags P b, ∏ j, F (flag a j) (x j) := by
  rw [historyValue,RingEvent.coef]
  split
  · next hb =>
      rw [tags,ite_eq_left hb,sum_image (fun _ _ _ _ h => Option.some.inj h)]
      refine sum_congr rfl fun a _ => ?_
      conv_rhs => rw [← mul_prod_erase _ _ (mem_univ a)]
      simp only [flag,decide_true]
      congr 1
      exact prod_congr rfl fun j hj => by simp [Ne.symm (mem_erase.mp hj).1]
  · next hb => simp [tags,hb,flag]

theorem history_evaluate (hs : WellFormed s) (hg : g ∈ RingAssignment.good (degrees s) P)
    (b : Bool) :
    historyValue (blockEntry p n) b (column s g) =
      evaluate b (RingPlace.weight p (rows s) (entries p n s)) g := by
  rw [historyValue_eq,evaluate]
  exact sum_congr rfl fun a _ => prod_congr rfl fun j _ => column_weight g p n hs hg j _

theorem history_bad (hg : g ∉ RingAssignment.good (degrees s) P) (b : Bool) :
    historyValue (blockEntry p n) b (column s g) = 0 := by
  rw [RingAssignment.mem_good] at hg
  push Not at hg
  obtain ⟨j,hj⟩ := hg
  change ∑ i ∈ group g j, degrees s i ≠ 2 at hj
  rw [historyValue_eq]
  refine sum_eq_zero fun a _ => prod_eq_zero (mem_univ j) ?_
  rw [blockEntry,column_size,ite_eq_right hj]

theorem shape_history (hs : WellFormed s) (P : ℕ) (b : Bool) :
    orderedSum (rows s) (degrees s) (RingPlace.weight p (rows s) (entries p n s)) P b =
      ((histories P s).map (historyValue (blockEntry p n) b)).sum / (P.factorial:ℂ) := by
  classical
  rw [orderedSum,histories,Multiset.map_map]
  congr 1
  change _ = ∑ g : Fin s.length → Fin P with Ordered (rows s) g,
    historyValue (blockEntry p n) b (column s g)
  refine sum_subset_zero_on_sdiff ?_ ?_ ?_
  · exact fun g hg => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2⟩
  · intro g hg
    obtain ⟨hg,hn⟩ := mem_sdiff.mp hg
    exact history_bad g p n (fun h => hn (mem_filter.mpr ⟨h,(mem_filter.mp hg).2⟩)) b
  · exact fun g hg => (history_evaluate g p n hs (mem_filter.mp hg).1 b).symm

def byTime (P : ℕ) (S : Multiset Shape) : Multiset (History P) := S.bind (histories P)

theorem blockValue_history (s : List ℕ) (u P : ℕ) (hd : u+s.sum = 2*P) (b : Bool) :
    blockValue p n b s u =
      ((byTime P (shapes s u)).map (historyValue (blockEntry p n) b)).sum /
        (P.factorial:ℂ) := by
  rw [blockValue,byTime,Multiset.map_bind,Multiset.sum_bind,div_eq_mul_inv,
    ← Multiset.sum_map_mul_right]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun x hx => ?_
  obtain ⟨hv,_,he⟩ := shape_info s u hx
  rw [approxShape,leadingValue,size_eq,he,hd,ite_eq_left (even_two_mul _),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2),shape_history p n hv,div_eq_mul_inv]

theorem blockValue_odd (s : List ℕ) (u : ℕ) (ho : Odd (u+s.sum)) (b : Bool) :
    blockValue p n b s u = 0 := by
  have h (x) (hx : x ∈ shapes s u) : approxShape p n b x = 0 := by
    rw [approxShape,leadingValue,size_eq,(shape_info s u hx).2.2,
      ite_eq_right (Nat.not_even_iff_odd.mpr ho)]
  rw [blockValue,Multiset.map_congr rfl h]
  simp

end Hubbard.RingSeries
