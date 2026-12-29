module

public import Hubbard.RingPathTimesHistory

/-!
# Splitting an auxiliary path into time columns

An empty first column costs no degree. Otherwise, write its degree as
`e + t`, with `e` the degree of the first letter and `t` the remaining
degree in that same column. This gives the same recursion for assigning
times to a path and for concatenating paths indexed by time.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Finset

namespace PathTimes

private theorem split_degree {M : Type*} [AddCommMonoid M] (k : ℕ) (F : ℕ → ℕ → M) :
    (∑ d ∈ Icc 1 k, ∑ e ∈ Icc 1 (min d 3), F d e) =
      ∑ e ∈ Icc 1 (min k 3), ∑ t ∈ range (k-e+1), F (e+t) e := by
  calc
    _ = ∑ d ∈ Icc 1 k, ∑ e ∈ Icc 1 (min k 3), if e ≤ d then F d e else 0 := by
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter]
      have h : Icc 1 (min d 3) = (Icc 1 (min k 3)).filter (· ≤ d) := by
        ext e
        rw [mem_Icc] at hd
        rw [mem_filter,mem_Icc,mem_Icc]
        omega
      rw [h]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [← sum_filter]
      rw [mem_Icc] at he
      symm
      refine sum_bij (fun t _ => e+t) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro t ht
        rw [mem_range] at ht
        rw [mem_filter,mem_Icc]
        omega
      · intro t _ t' _ h
        exact Nat.add_left_cancel h
      · intro d hd
        rw [mem_filter,mem_Icc] at hd
        exact ⟨d-e,mem_range.mpr (by omega),Nat.add_sub_of_le hd.2⟩

private theorem swap_pairs {α β γ δ M : Type*} [AddCommMonoid M]
    (s : Finset α) (t : Finset β) (u : Finset γ) (v : Finset δ)
    (F : α → β → γ → δ → M) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ v, F a b c d) =
      ∑ c ∈ u, ∑ d ∈ v, ∑ a ∈ s, ∑ b ∈ t, F a b c d := by
  simp_rw [← sum_product' (s := s) (t := t),← sum_product' (s := u) (t := v)]
  exact sum_comm

private theorem reorder {M : Type*} [AddCommMonoid M] (k : ℕ)
    (F : ℕ → Fin 2 → ℕ → ℕ → Fin 2 → M) :
    (∑ d ∈ Icc 1 k, ∑ u, ∑ e ∈ Icc 1 (min d 3), ∑ w ∈ Icc 1 e, ∑ v, F d u e w v) =
      ∑ e ∈ Icc 1 (min k 3), ∑ w ∈ Icc 1 e, ∑ v,
        ∑ t ∈ range (k-e+1), ∑ u, F (e+t) u e w v := by
  calc
    _ = ∑ d ∈ Icc 1 k, ∑ e ∈ Icc 1 (min d 3), ∑ u, ∑ w ∈ Icc 1 e, ∑ v, F d u e w v :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [split_degree]
      exact sum_congr rfl fun _ _ => swap_pairs _ _ _ _ _

/-- Peel off either an empty first column, or its first letter. -/
theorem pathTimes_step (r k P : ℕ) (i j : Fin 2) :
    pathTimes r k i j (P+1) =
      (pathTimes r k i j P).map (Fin.cons []) +
      ∑ e ∈ Icc 1 (min k 3), ∑ w ∈ Icc 1 e, ∑ v,
        (pathTimes r (k-e) v j (P+1)).map (prepend (entryPiece r w e i v)) := by
  have h : range (k+1) = insert 0 (Icc 1 k) := by
    ext d
    rw [mem_range,mem_insert,mem_Icc]
    omega
  rw [pathTimes,each_sum,h,sum_insert (by simp)]
  congr 1
  · rw [each_sum,sum_eq_single i]
    · simp [paths_zero]
    · intro u _ hu
      simp [paths_zero,Ne.symm hu]
    · simp
  calc
    _ = ∑ d ∈ Icc 1 k, ∑ u, ∑ e ∈ Icc 1 (min d 3), ∑ w ∈ Icc 1 e, ∑ v,
        (paths r (d-e) v u).bind fun s =>
          (pathTimes r (k-d) u j P).map (Fin.cons (entryPiece r w e i v :: s)) := by
      refine sum_congr rfl fun d hd => ?_
      rw [each_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [paths_step r (mem_Icc.mp hd).1]
      simp only [each_sum,bind_sum,Multiset.bind_map]
    _ = _ := by
      rw [reorder]
      refine sum_congr rfl fun e _ => sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
      conv_rhs => rw [pathTimes]
      simp only [each_sum,map_sum,Multiset.map_bind,Multiset.map_map,Function.comp_def,
        prepend_cons,Nat.add_sub_cancel_left,Nat.sub_sub]

theorem bind_step (r k P : ℕ) (i j : Fin 2) :
    (paths r k i j).bind (histories (P+1)) =
      ((paths r k i j).bind (histories P)).map (Fin.cons []) +
      ∑ e ∈ Icc 1 (min k 3), ∑ w ∈ Icc 1 e, ∑ v,
        ((paths r (k-e) v j).bind (histories (P+1))).map (prepend (entryPiece r w e i v)) := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have he : (Fin.cons [] (fun _ : Fin P => []) : History (P+1)) = fun _ => [] := by
      funext b
      cases b using Fin.cases <;> simp
    by_cases hij : i = j <;> simp [paths_zero,hij,histories_nil,he]
  rw [paths_step r hk]
  simp only [each_sum,bind_sum,Multiset.bind_map,map_sum,Multiset.map_bind,
    ← sum_add_distrib,← Multiset.bind_add]
  refine sum_congr rfl fun e _ => sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
  refine Multiset.bind_congr fun s hs => ?_
  exact histories_cons P (r := r) rfl (path_info r (k-e) v j hs).2.1

theorem bind_zero (r k : ℕ) (i j : Fin 2) :
    (paths r k i j).bind (histories 0) = pathTimes r k i j 0 := by
  rw [pathTimes]
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · by_cases hij : i = j <;> simp [paths_zero,hij,histories_nil]
  rw [paths_step r hk,ite_eq_right (by omega)]
  simp [each_sum,bind_sum,Multiset.bind_map,histories_zero_cons]

end PathTimes

/-- Time assignments on a single auxiliary row agree, with multiplicity,
with all choices of the intermediate indices and column degrees. -/
theorem pathTimes_eq (r k P : ℕ) (i j : Fin 2) :
    (paths r k i j).bind (histories P) = pathTimes r k i j P := by
  induction P generalizing k i with
  | zero => exact PathTimes.bind_zero r k i j
  | succ P ih =>
    induction k using Nat.strong_induction_on generalizing i with
    | ind k ihk =>
      rw [PathTimes.bind_step,PathTimes.pathTimes_step,ih]
      refine congrArg (_ + ·) (sum_congr rfl fun e he =>
        sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_)
      rw [mem_Icc] at he
      rw [ihk (k-e) (by omega) v]

end Hubbard.RingSeries
