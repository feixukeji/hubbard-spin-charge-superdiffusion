module

public import Hubbard.RingProgram
public import Hubbard.RingHistoryAppend

/-! # Degree counters for traces and scalar sources -/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Finset
variable {K : ℕ}

theorem each_eq_sum {α β : Type*} (s : Finset α) (f : α → Multiset β) :
    each s f = ∑ i ∈ s, f i := by
  classical
  unfold each
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [insert_val_of_notMem h,Multiset.cons_bind,ih,sum_insert h]

theorem runs_down (z : Bool) (r : ℕ) (x y : Level K) (h : y.1 < x.1) (P : ℕ) :
    runs (counter K z r) x y P = 0 := by
  induction P generalizing x with
  | zero =>
    rw [runs,ite_eq_right]
    rintro rfl
    exact lt_irrefl _ h
  | succ P ih =>
    rw [runs,each_eq_sum]
    refine sum_eq_zero fun u _ => ?_
    rcases lt_or_ge u.1 x.1 with hu|hu
    · rw [counter,ite_eq_right (not_le.mpr hu),Multiset.zero_bind]
    simp [ih u (h.trans_le hu)]

def readLevel (K : ℕ) (a : ℕ) (i : Fin 2) : Level K :=
  (⟨min a K,by omega⟩,i)

theorem step_runs (z : Bool) (r : ℕ) (x y : Level K) (h : x.1 ≤ y.1) (P : ℕ) :
    runs (counter K z r) x y (P+1) =
      each (range (y.1.val-x.1.val+1)) fun d => each univ fun u =>
        (choices z r d x.2 u).bind fun s =>
          (runs (counter K z r) (readLevel K (x.1.val+d) u) y P).map (Fin.cons s) := by
  rw [runs,each_eq_sum]
  let R : Level K → Multiset (History (P+1)) := fun v =>
    (counter K z r x v).bind fun s => (runs (counter K z r) v y P).map (Fin.cons s)
  have he : ∑ v, R v = ∑ v with x.1 ≤ v.1 ∧ v.1 ≤ y.1, R v := by
    symm
    refine sum_subset (filter_subset _ _) fun v _ hv => ?_
    simp only [mem_filter,mem_univ,true_and] at hv
    by_cases ha : x.1 ≤ v.1
    · have hu : y.1 < v.1 := lt_of_not_ge (fun h' => hv ⟨ha,h'⟩)
      simp [R,runs_down z r v y hu P]
    simp [R,counter,ha]
  refine he.trans ?_
  simp only [each_eq_sum]
  rw [← sum_product']
  symm
  refine sum_bij (fun du _ => readLevel K (x.1.val+du.1) du.2) ?_ ?_ ?_ ?_
  · rintro ⟨d,u⟩ hd
    simp only [mem_product,mem_range] at hd
    simp only [mem_filter,mem_univ,true_and,readLevel,Fin.le_def]
    omega
  · rintro ⟨d,u⟩ hd ⟨e,v⟩ he h'
    simp only [mem_product,mem_range] at hd he
    simp only [readLevel,Prod.mk.injEq,Fin.ext_iff] at h' ⊢
    omega
  · rintro ⟨a,u⟩ ha
    simp only [mem_filter,Fin.le_def] at ha
    refine ⟨(a.val-x.1.val,u),mem_product.mpr ⟨mem_range.mpr (by omega),mem_univ _⟩,?_⟩
    refine Prod.ext ?_ rfl
    apply Fin.ext
    change min (x.1.val+(a.val-x.1.val)) K = a.val
    rw [Nat.add_sub_of_le ha.2.1,min_eq_left (by omega)]
  · rintro ⟨d,u⟩ hd
    simp only [mem_product,mem_range] at hd
    have ha : x.1 ≤ (readLevel K (x.1.val+d) u).1 := by
      simp only [readLevel,Fin.le_def]; omega
    have he' : (readLevel K (x.1.val+d) u).1.val-x.1.val = d := by
      simp only [readLevel]; omega
    unfold R
    rw [counter,ite_eq_left ha,he']
    rfl

theorem runs_trace (r : ℕ) (x y : Level K) (h : x.1 ≤ y.1) (P : ℕ) :
    runs (counter K false r) x y P = pathTimes r (y.1.val-x.1.val) x.2 y.2 P := by
  induction P generalizing x with
  | zero =>
    have he : x = y ↔ y.1.val-x.1.val = 0 ∧ x.2 = y.2 := by
      rw [Prod.ext_iff,Fin.ext_iff]; omega
    simp only [runs,pathTimes,he]
  | succ P ih =>
    rw [step_runs _ _ _ _ h,pathTimes]
    refine Multiset.bind_congr fun d hd => Multiset.bind_congr fun i _ => ?_
    have hd' := mem_range.mp (show d ∈ range (y.1.val-x.1.val+1) from hd)
    have he : (readLevel K (x.1.val+d) i).1 ≤ y.1 := by
      simp only [readLevel,Fin.le_def]; omega
    have he' : y.1.val - (readLevel K (x.1.val+d) i).1.val = y.1.val-x.1.val-d := by
      simp only [readLevel]; omega
    simp only [choices,Bool.false_eq_true,ite_false,ih _ he,he']
    rfl

theorem runs_same (z : Bool) (r : ℕ) (x y : Level K) (h : x.1 = y.1) (P : ℕ) :
    runs (counter K z r) x y P = if x.2 = y.2 then {fun _ => []} else 0 := by
  induction P generalizing x with
  | zero => simp [runs,Prod.ext_iff,h]
  | succ P ih =>
    have hm : readLevel K (x.1.val+0) x.2 = x := by
      simp [readLevel,min_eq_left (show x.1.val ≤ K by omega)]
    have hc (i j) : choices z r 0 i j = if i = j then {[]} else 0 := by
      cases z <;> simp [choices,paths_zero]
    rw [step_runs _ _ _ _ h.le,show y.1.val-x.1.val = 0 by omega,each_eq_sum,
      zero_add,range_one,sum_singleton,each_eq_sum,sum_eq_single_of_mem x.2 (mem_univ _)]
    · rw [hc,ite_eq_left rfl,Multiset.singleton_bind,hm,ih _ h]
      split
      · rw [Multiset.map_singleton]
        congr 1
        funext i
        cases i using Fin.cases <;> simp
      · simp
    · intro i _ hi
      rw [hc,ite_eq_right (Ne.symm hi),Multiset.zero_bind]

end Hubbard.RingSeries
