module

public import Hubbard.RingOrigin

/-!
# Cyclic products with a marked interval

`close` sums over every possible starting site on a labelled ring. The
physical factors in each pair of complementary intervals commute, which
justifies cycling the auxiliary trace even over a noncommutative algebra.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Finset AuxSplit AuxConvolution AuxRebuild AuxHermitian AuxTile
open scoped Fin.CommRing
variable {L : ℕ} {A : Type*} [Ring A]

def close (X : Family L A) (k : ℕ) : A := ∑ a, Matrix.trace (X a 0 L k)

theorem close_add (X Y : Family L A) (k : ℕ) :
    close (X+Y) k = close X k + close Y k := by
  simp only [close,Pi.add_apply,Matrix.trace_add,sum_add_distrib]

theorem close_sub (X Y : Family L A) (k : ℕ) :
    close (X-Y) k = close X k - close Y k := by
  simp only [close,Pi.sub_apply,Matrix.trace_sub,sum_sub_distrib]

theorem close_mark (X : Family L A) (k : ℕ) :
    close (fun a => mark (X a)) k = L • close X k := by
  simp only [close,mark,Nat.sub_zero,Matrix.trace_smul,Finset.smul_sum]

theorem trace_cycle {X Y : Mat A} (h : Apart X Y) :
    Matrix.trace (X*Y) = Matrix.trace (Y*X) := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (h _ _ _ _).eq

theorem conv_cycle {X Y : ℕ → Mat A} (h : ∀ i j, Apart (X i) (Y j)) (k : ℕ) :
    Matrix.trace (conv X Y k) = Matrix.trace (conv Y X k) := by
  rw [conv,conv,Matrix.trace_sum,Matrix.trace_sum]
  refine sum_bij (fun i _ => k-i) ?_ ?_ ?_ ?_
  · intro i _; rw [mem_range]; omega
  · intro i hi j hj e; rw [mem_range] at hi hj; omega
  · intro i hi
    rw [mem_range] at hi
    exact ⟨k-i,mem_range.mpr (by omega),by omega⟩
  · intro i hi
    rw [mem_range] at hi
    rw [show k-(k-i) = i by omega]
    exact trace_cycle (h _ _)

variable [NeZero L] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {c : Fin L → Spin → A} {X Y : Family L A}

omit [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] in
theorem Coherent.turn (h : Coherent X) {m : ℕ} (hm : m ≤ L) (a : Fin L) :
    X (a+m) (L-m) L = X a 0 m := by
  have he : a + m + ((L-m:ℕ):Fin L) = a := by
    rw [add_assoc,← Nat.cast_add,Nat.add_sub_of_le hm,Fin.natCast_self,add_zero]
  have ht := h (a+m) (L-m) m (by omega)
  rwa [Nat.sub_add_cancel hm,he] at ht

theorem cyclic (hc : CAR c) (hx : Coherent X) (hy : Coherent Y)
    (hX : Supported c X) (hY : Supported c Y) (k : ℕ) :
    close (times X Y) k = close (times Y X) k := by
  simp only [close,times,product,Matrix.trace_sum]
  rw [sum_comm, sum_comm (s := univ) (t := Icc 0 L)]
  refine sum_bij (fun m _ => L-m) ?_ ?_ ?_ ?_
  · intro m _; rw [mem_Icc]; omega
  · intro i hi j hj e; rw [mem_Icc] at hi hj; omega
  · intro m hm
    rw [mem_Icc] at hm
    exact ⟨L-m,mem_Icc.mpr (by omega),by omega⟩
  · intro m hm
    have hm' := (mem_Icc.mp hm).2
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.addRight (m:Fin L)) (fun a =>
      Matrix.trace (conv (Y a 0 (L-m)) (X a (L-m) L) k)))
    refine sum_congr rfl fun a _ => ?_
    have he := hy a m (L-m) (by omega)
    rw [Nat.add_sub_of_le hm'] at he
    change _ = Matrix.trace (conv (Y (a+m) 0 (L-m)) (X (a+m) (L-m) L) k)
    rw [← he,hx.turn hm']
    exact conv_cycle (fun i j => apart_of_mem (read_car hc a)
      (hX a 0 m i (Nat.zero_le _) hm') (hY a m L j hm' le_rfl)) k

omit [NeZero L] in
theorem Supported.mark (hx : Supported c X) : Supported c (fun a => mark (X a)) := by
  intro a l r k h hr i j
  change RingSeries.mark (X a) l r k i j ∈ _
  rw [RingSeries.mark,Matrix.smul_apply]
  exact (localAlg _ _ _).nsmul_mem (hx a l r k h hr i j) _

omit [NeZero L] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] in
theorem close_assoc (Z : Family L A) (k : ℕ) :
    close (times (times X Y) Z) k = close (times X (times Y Z)) k :=
  sum_congr rfl fun _ _ => congrArg Matrix.trace (product_assoc ..)

variable (c) (U : ℝ)

/-- The trace coefficient with a marked site. The length of the first tile
counts possible choices of that site within the tile. Division by `L`
therefore counts each cyclic tiling once, including repeated tile types. -/
def ringTrace (k : ℕ) : A :=
  (L:ℂ)⁻¹ • close (times (fun a => mark (tile c U a)) (tiled c U)) k

variable {c}

theorem ringTrace_self (hc : CAR c) (k : ℕ) : star (ringTrace c U k) = ringTrace c U k := by
  rw [ringTrace,star_smul,show star ((L:ℂ)⁻¹) = (L:ℂ)⁻¹ by simp,close,star_sum]
  congr 1
  refine sum_congr rfl fun a _ => trace_self ?_
  rw [times,product,reflect_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [conv,reflect_sum]
  refine sum_congr rfl fun i _ => ?_
  have h : Apart (mark (tile c U a) 0 m i) (tiled c U a m L (k-i)) := apart_of_mem (read_car hc a)
    (((supported_tile c U).mark) a 0 m i (Nat.zero_le _) (mem_Icc.mp hm).2)
    (rebuild_mem (read c a) U (range L) m L (k-i))
  rw [reflect_mul h,tiled,reflect_rebuild _ _ (read_car hc a),mark,tile,
    ← Nat.cast_smul_eq_nsmul ℂ,reflect_smul,reflect_W']
  simp

end Hubbard.RingSeries
