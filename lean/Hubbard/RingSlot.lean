module

public import Hubbard.RingProgram

/-!
# One counter slot in a time layer

The only paths contributing to a single-slot transfer have total degree
two. They are the site and bond tiles, and an ordered pair of linear
tiles. Translating both letters back from the centre of the ring leaves
the positive separation of the pair unchanged.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.RingSeries
open Finset Line RingMarked
open RingLocalGenerator (V generator)

namespace Slot

private theorem each_single {α β : Type*} (a : α) (f : α → Multiset β) :
    each {a} f = f a := by simp [each]

private theorem each_sum {α β : Type*} (s : Finset α) (f : α → Multiset β) :
    each s f = ∑ a ∈ s, f a := by
  simpa only [Multiset.sum_map_singleton] using
    total_each s f (fun x => ({x} : Multiset β))

private theorem each_two {β : Type*} (f : ℕ → Multiset β) :
    each (Icc 1 2) f = f 1 + f 2 := by
  have he : Icc 1 2 = ({1,2} : Finset ℕ) := by
    ext d
    rw [mem_Icc,mem_insert,mem_singleton]
    omega
  rw [each_sum,he,sum_pair (by decide)]

private theorem last_letter (r w d : ℕ) (i j : Fin 2) :
    (each univ fun u => (paths r 0 u j).map (List.cons (entryPiece r w d i u))) =
      {[entryPiece r w d i j]} := by
  rw [each_sum,sum_eq_single_of_mem j (mem_univ _)]
  · simp [paths_zero]
  · intro u _ hu
    simp [paths_zero,hu]

end Slot

theorem paths_one (r : ℕ) (i j : Fin 2) :
    paths r 1 i j = {[entryPiece r 1 1 i j]} := by
  rw [paths_step r (by decide : 0 < 1),min_eq_left (by decide),Icc_self,
    Slot.each_single,Icc_self,Slot.each_single]
  exact Slot.last_letter r 1 1 i j

theorem paths_two (r : ℕ) (i j : Fin 2) :
    paths r 2 i j = ({[entryPiece r 1 2 i j]} + {[entryPiece r 2 2 i j]}) +
      each univ (fun u => {[entryPiece r 1 1 i u,entryPiece r 1 1 u j]}) := by
  rw [paths_step r (by decide : 0 < 2),min_eq_left (by decide),Slot.each_two,
    Icc_self,Slot.each_single,Slot.each_two,add_comm]
  simp only [show 2 - 1 = (1:ℕ) from rfl,Nat.sub_self,Slot.last_letter,paths_one,
    Multiset.map_singleton]

variable {K : ℕ}

theorem counter_zero (r : ℕ) (z : Bool) (x y : Level K) (h : x.1 = y.1) :
    counter K z r x y = if x = y then {[]} else 0 := by
  have he : x = y ↔ x.2 = y.2 := by rw [Prod.ext_iff,and_iff_right h]
  cases z <;> simp [counter,h,choices,paths_zero,he]

theorem counter_one (r : ℕ) (z : Bool) (x y : Level K) (h : x.1.val + 1 = y.1.val) :
    counter K z r x y =
      if z ∧ x.2 ≠ y.2 then 0 else {[⟨r,1,1,diagSlot z x.2 y.2⟩]} := by
  rw [counter,ite_eq_left (by omega : x.1 ≤ y.1),show y.1.val - x.1.val = 1 by omega]
  cases z <;> by_cases he : x.2 = y.2 <;>
    simp [choices,he,paths_one,spinPiece,entryPiece,diagSlot]

/-- The actual degree is the counter increment. A scalar slot can only
stay at its current level or advance by one. -/
theorem counter_degree {r : ℕ} {z : Bool} {x y : Level K} {s : Shape}
    (hs : s ∈ counter K z r x y) :
    x.1.val + size s = y.1.val ∧ (z → size s ≤ 1) := by
  rw [counter] at hs
  split at hs
  next hle =>
    cases z with
    | false =>
      have hd := (path_info r (y.1.val-x.1.val) x.2 y.2 hs).2.2
      exact ⟨by omega,by simp⟩
    | true =>
      simp only [choices,ite_true] at hs
      split at hs
      next h =>
        rw [Multiset.mem_singleton] at hs
        subst s
        have hd : size (List.replicate (y.1.val-x.1.val) (spinPiece r)) =
            y.1.val-x.1.val := by simp [size,spinPiece]
        rw [hd]
        exact ⟨by omega,fun _ => h.2⟩
      · simp at hs
  · simp at hs

variable (p : Model) (n : ℕ) [NeZero n] (b : Bool)

theorem twoPoint_same_row {v w : Piece} (h : v.row = w.row) :
    twoPoint p n b v w =
      ∑ t ∈ Ico 1 n, observe p b (v.value p n * ringShift (t:Fin (2*n)) (w.value p n)) :=
  RingPlace.same_row p ![v.row,w.row] ![v.value p n,w.value p n] b (i := 0) (j := 1) h

namespace Slot

theorem shift_value (t r w d : ℕ) (i j : Fin 2) :
    ringShift (-(n:Fin (2*n)) + (t:Fin (2*n))) ((entryPiece r w d i j).value p n) =
      V p n t w d i j := by
  rw [value_shift,← add_assoc,add_neg_cancel,zero_add,RingLocalGenerator.V]

theorem shift_origin (r w d : ℕ) (i j : Fin 2) :
    ringShift (-(n:Fin (2*n))) ((entryPiece r w d i j).value p n) = V p n 0 w d i j := by
  simpa only [Nat.cast_zero,add_zero] using shift_value p n 0 r w d i j

theorem block_single (r w : ℕ) (i j : Fin 2) :
    blockEntry p n b [entryPiece r w 2 i j] = observe p b (V p n 0 w 2 i j) := by
  rw [blockEntry,ite_eq_left (by rfl),localWeight,← shift_origin p n r,observe_shift]

theorem block_pair (r : ℕ) (i u j : Fin 2) :
    blockEntry p n b [entryPiece r 1 1 i u,entryPiece r 1 1 u j] =
      ∑ t ∈ Ico 1 n, observe p b (V p n 0 1 1 i u * V p n t 1 1 u j) := by
  rw [blockEntry,ite_eq_left (by rfl),localWeight,
    twoPoint_same_row p n b (v := entryPiece r 1 1 i u) (w := entryPiece r 1 1 u j) rfl]
  refine sum_congr rfl fun t _ => ?_
  rw [← observe_shift p b (-(n:Fin (2*n))),map_mul,← ringShift_add,shift_origin,shift_value]

end Slot

/-- The full sum over the actual degree-two paths, before taking a limit. -/
theorem paths_two_generator (r : ℕ) (i j : Fin 2) :
    ((paths r 2 i j).map (localStep p n b)).sum = generator p n b i j := by
  rw [paths_two,← RingLocalGenerator.generator_entry]
  simp only [Multiset.map_add,Multiset.sum_add,total_each,Multiset.map_singleton,
    Multiset.sum_singleton,localStep,Slot.block_single,Slot.block_pair]
  rw [← Finset.mul_sum,sum_comm (s := univ) (t := Ico 1 n),← mul_add,← mul_add]

theorem transfer_counter (K r : ℕ) (z : Bool) (x y : Level K) :
    transfer (counter K z r) p n b x y =
      if z = false ∧ x.1.val + 2 = y.1.val then generator p n b x.2 y.2 else 0 := by
  rw [transfer,Matrix.of_apply]
  split
  next h =>
    obtain ⟨rfl,hd⟩ := h
    rw [counter,ite_eq_left (by omega : x.1 ≤ y.1),show y.1.val - x.1.val = 2 by omega]
    exact paths_two_generator p n b r x.2 y.2
  next h =>
    refine Multiset.sum_eq_zero fun a ha => ?_
    obtain ⟨s,hs,rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨hd,hz⟩ := counter_degree hs
    have hne : size s ≠ 2 := by
      intro he
      apply h
      refine ⟨?_,by omega⟩
      cases z with
      | false => rfl
      | true => have := hz rfl; omega
    rw [localStep,blockEntry,ite_eq_right hne,mul_zero]

/-- The rate is uniform in the counter cutoff, row, marking, scalar flag
and both endpoints. -/
theorem transfer_counter_limit (hf : p.h = 0) (hβ : 0 < p.β) (hu : p.U ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 8 ≤ n → ∀ (K r : ℕ) (z b : Bool)
      (x y : Level K),
      ‖transfer (counter K z r) p n b x y - drift K z p b x y‖ ≤ C / ((2*n:ℕ):ℝ) := by
  obtain ⟨C,hC,h⟩ := RingLocalGenerator.limit p hf hβ hu
  refine ⟨C,hC,?_⟩
  intro n inst hn K r z b x y
  rw [transfer_counter,drift,Matrix.of_apply]
  split
  · rw [← RingLocalGenerator.generator_entry]
    exact h n hn x.2 y.2 b
  · rw [sub_zero,norm_zero]
    exact div_nonneg hC.le (by positivity)

end Hubbard.RingSeries
