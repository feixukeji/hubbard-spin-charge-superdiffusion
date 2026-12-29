module

public import Hubbard.RingPaths
public import Mathlib.Algebra.BigOperators.Ring.Multiset

/-! # Exact evaluation of the enumerated paths on the physical ring -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.RingSeries
open AuxRebuild Line RingMarked Fock Finset

variable (p : Model) {n k : ℕ} [NeZero n]

theorem active_short (a : Fin (2*n)) (l : ℕ) (hk : 0 < k) (i j : Fin 2) :
    tiled annihilator p.U a l (2*n) k i j =
      ∑ d ∈ Icc 1 (min k 3), ∑ w ∈ Icc 1 d, ∑ u : Fin 2, ∑ x : Fin (2*n),
        if l ≤ x.val ∧ x.val+w ≤ 2*n then
          tile annihilator p.U (a+x) 0 w d i u *
            tiled annihilator p.U a (x.val+w) (2*n) (k-d) u j else 0 := by
  rw [active p a l hk]
  symm
  refine sum_subset_zero_on_sdiff (s₁ := Icc 1 (min k 3)) (s₂ := orders k) ?_ ?_ ?_
  · intro d h
    rw [mem_Icc] at h
    exact mem_orders.mpr (by omega)
  · intro d hd
    rw [mem_sdiff,mem_Icc,mem_orders] at hd
    refine sum_eq_zero fun w _ => sum_eq_zero fun u _ => sum_eq_zero fun x _ => ?_
    split
    · rw [tile,AuxInsertion.tile_short _ (read_car (car_chain _) _) _ _ _ _ (by omega),
        Matrix.zero_apply,zero_mul]
    · rfl
  · intro d hd
    rw [mem_Icc] at hd
    apply sum_subset
    · intro w hw
      rw [mem_Icc] at hw; rw [mem_range]; omega
    intro w _ hw
    rw [mem_Icc] at hw
    refine sum_eq_zero fun u _ => sum_eq_zero fun x _ => ?_
    split
    · by_cases h : w = 0
      · rw [h,tile,W'_empty _ _ _ le_rfl,Matrix.zero_apply,zero_mul]
      rw [tile,W'_short _ _ (read_car (car_chain _) _) (by omega),Matrix.zero_apply,zero_mul]
    · rfl

theorem sumFrom_row (l : ℕ → ℕ) (v : Piece) (S : Multiset Shape) :
    ((S.map (List.cons v)).map (sumFrom p n l)).sum =
      scale n v.deg • ∑ x : Fin (2*n),
        if l v.row ≤ x.val ∧ x.val+v.width ≤ 2*n then
          ringShift x (v.value p n) * (S.map (sumFrom p n (next l v x.val))).sum else 0 := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons s S ih =>
    rw [Multiset.map_cons,Multiset.map_cons,Multiset.sum_cons,ih,sumFrom_cons,← smul_add,
      ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    split <;> simp [mul_add]

theorem value_shift (x : Fin (2*n)) (r w d : ℕ) (i j : Fin 2) :
    ringShift x ((entryPiece r w d i j).value p n) =
      tile annihilator p.U ((n:Fin (2*n))+x) 0 w d i j := by
  simpa only [sub_self,add_zero,headMatrix,Bool.false_eq_true,ite_false,entryPiece,Piece.value] using
    entry_shift p false x (n:Fin (2*n)) w d i j

theorem path_sum (r k : ℕ) (i j : Fin 2) (l : ℕ → ℕ) :
    ((paths r k i j).map (sumFrom p n l)).sum =
      scale n k • tiled annihilator p.U (n:Fin (2*n)) (l r) (2*n) k i j := by
  induction k using Nat.strong_induction_on generalizing l i with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · rw [paths_zero,tiled,rebuild_zero _ (read_car (car_chain _) _)]
      by_cases he : i = j <;> simp [scale,he,Matrix.one_apply,sumFrom_nil]
    rw [paths_step r hk,active_short p _ _ hk]
    simp only [total_each,Finset.smul_sum]
    refine sum_congr rfl fun d hd => sum_congr rfl fun w _ => sum_congr rfl fun u _ => ?_
    rw [mem_Icc] at hd
    rw [sumFrom_row,Finset.smul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [value_shift,ih (k-d) (by omega)]
    simp only [next,entryPiece,Function.update_self]
    split
    · rw [mul_smul_comm,smul_smul,← scale_add,Nat.add_sub_of_le (by omega : d ≤ k)]
    · rw [smul_zero,smul_zero]

theorem trace_sum (r k : ℕ) :
    ((traces r k).map (sumShape p n)).sum = intervalTrace p (n:Fin (2*n)) k := by
  rw [traces,total_each,intervalTrace,Matrix.trace,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show sumShape p n = sumFrom p n 0 from funext fun s => sumShape_eq p s,path_sum]
  rfl

theorem join_sum (S T : Multiset Shape)
    (hd : ∀ s ∈ S, ∀ t ∈ T, ∀ v ∈ s, ∀ w ∈ t, v.row ≠ w.row) :
    ((joinShapes S T).map (sumShape p n)).sum =
      (S.map (sumShape p n)).sum * (T.map (sumShape p n)).sum := by
  rw [joinShapes,Multiset.map_bind,Multiset.sum_bind,← Multiset.sum_map_mul_right]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl fun s hs => ?_
  rw [Multiset.map_map,← Multiset.sum_map_mul_left]
  exact congrArg Multiset.sum
    (Multiset.map_congr rfl fun t ht => sumShape_append p s t (hd s hs t ht))

theorem product_sum (s : List ℕ) :
    ((traceShapes s).map (sumShape p n)).sum = intervalProduct p (n:Fin (2*n)) s := by
  induction s with
  | nil => simp [traceShapes,intervalProduct,sumShape_nil]
  | cons k s ih =>
    rw [traceShapes,join_sum,trace_sum,ih]
    · rfl
    · intro x hx y hy v hv w hw
      obtain ⟨i,_,hi⟩ := mem_each.mp hx
      rw [(path_info _ _ i i hi).2.1 v hv]
      exact ((trace_info s hy).2.1 w hw).ne'

theorem spinPiece_sum (r : ℕ) :
    sumShape p n [spinPiece r] = spinCoeff n := by
  rw [sumShape_eq,sumFrom_cons]
  have h (x : Fin (2*n)) : x.val+1 ≤ 2*n := x.isLt
  simp only [spinPiece,Piece.value,Pi.zero_apply,Nat.zero_le,h,and_self,ite_true,
    sumFrom_nil,mul_one,spinCoeff]
  rw [← Gaussian.spin_sum]
  exact congrArg (scale n 1 • ·)
    (RingWindow.translates_sum (fun x _ => Gaussian.spinAt_translate n x)).symm

theorem shapes_sum (s : List ℕ) (u : ℕ) :
    ((shapes s u).map (sumShape p n)).sum =
      spinCoeff n ^ u * intervalProduct p (n:Fin (2*n)) s := by
  induction u with
  | zero => rw [shapes,pow_zero,one_mul,product_sum]
  | succ u ih =>
    rw [shapes,Multiset.map_map,pow_succ',mul_assoc,← ih,← Multiset.sum_map_mul_left]
    apply congrArg Multiset.sum
    refine Multiset.map_congr rfl fun x hx => ?_
    rw [← spinPiece_sum p (s.length+u)]
    refine sumShape_append p [spinPiece (s.length+u)] x ?_
    intro v hv w hw
    rw [List.mem_singleton] at hv
    subst v
    exact ((shape_info s u hx).2.1 w hw).ne'

end Hubbard.RingSeries
