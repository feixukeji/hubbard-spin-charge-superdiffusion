module

public import Hubbard.RingCounter
public import Hubbard.RingPathTimes

/-! # The coefficient of a single scalar source -/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Line RingPlace Finset
variable {K : ℕ}

theorem histories_succ (P : ℕ) (v : Piece) :
    histories (P+1) [v] =
      (histories P [v]).map (Fin.cons []) + {Fin.cons [v] (fun _ => [])} := by
  rw [PathTimes.histories_cons P (v := v) rfl (by simp [AtRow]),
    PathTimes.histories_nil,Multiset.map_singleton]
  rfl

theorem runs_spin (r : ℕ) (x y : Level K) (h : x.1.val+1 = y.1.val) (he : x.2 = y.2) (P : ℕ) :
    runs (counter K true r) x y P = histories P [spinPiece r] := by
  induction P with
  | zero =>
    have hne : x ≠ y := by rintro rfl; omega
    simp [runs,hne,PathTimes.histories_zero_cons]
  | succ P ih =>
    have h₀ : readLevel K (x.1.val+0) x.2 = x := by
      simp [readLevel,min_eq_left (show x.1.val ≤ K by omega)]
    have h₁ : readLevel K (x.1.val+1) x.2 = y := by
      refine Prod.ext (Fin.ext ?_) he
      change min (x.1.val+1) K = y.1.val
      rw [h,min_eq_left (by omega)]
    have hs : ∀ d ∈ range 2, ∀ u, choices true r d x.2 u =
        if x.2 = u then {List.replicate d (spinPiece r)} else 0 := by
      intro d hd u
      rw [mem_range] at hd
      simp [choices,show d ≤ 1 by omega]
    rw [step_runs _ _ _ _ (by omega),show y.1.val-x.1.val+1 = 2 by omega,each_eq_sum,
      sum_range_succ,range_one,sum_singleton,histories_succ]
    have hstep (d : ℕ) (hd : d ∈ range 2) :
        (each univ fun u => (choices true r d x.2 u).bind fun s =>
          (runs (counter K true r) (readLevel K (x.1.val+d) u) y P).map
            (fun h => (Fin.cons s h : History (P+1)))) =
          (runs (counter K true r) (readLevel K (x.1.val+d) x.2) y P).map
            (Fin.cons (List.replicate d (spinPiece r))) := by
      rw [each_eq_sum,sum_eq_single_of_mem x.2 (mem_univ _)]
      · rw [hs d hd,ite_eq_left rfl,Multiset.singleton_bind]
      intro i _ hi
      rw [hs d hd,ite_eq_right (Ne.symm hi),Multiset.zero_bind]
    rw [hstep 0 (by decide),hstep 1 (by decide),h₀,h₁,ih,runs_same _ _ _ _ rfl]
    simp

theorem byTime_trace (P : ℕ) (s : List ℕ) :
    byTime P (traceShapes s) = timeProduct P s := by
  induction s with
  | nil => rw [traceShapes,byTime,Multiset.singleton_bind,PathTimes.histories_nil,timeProduct]
  | cons k s ih =>
    rw [traceShapes,byTime_join,ih,timeProduct]
    · congr 1
      rw [byTime,traces,timeTraces,each,each,Multiset.bind_assoc]
      exact Multiset.bind_congr fun i _ => pathTimes_eq s.length k P i i
    intro x hx y hy v hv w hw
    obtain ⟨i,_,hi⟩ := mem_each.mp hx
    rw [(path_info _ _ i i hi).2.1 v hv]
    exact ((trace_info s hy).2.1 w hw).ne'

theorem byTime_shapes (P : ℕ) (s : List ℕ) (u : ℕ) :
    byTime P (shapes s u) = timeShapes P s u := by
  induction u with
  | zero => exact byTime_trace P s
  | succ u ih =>
    let v := spinPiece (s.length+u)
    have he : shapes s (u+1) = joinShapes {[v]} (shapes s u) := by
      rw [shapes,joinShapes,Multiset.singleton_bind]
      rfl
    rw [he,byTime_join,ih,timeShapes]
    · rw [byTime,Multiset.singleton_bind]
    intro x hx y hy a ha b hb
    rw [Multiset.mem_singleton] at hx
    rw [hx,List.mem_singleton] at ha
    subst a
    exact ((shape_info s u hy).2.1 b hb).ne'

end Hubbard.RingSeries
