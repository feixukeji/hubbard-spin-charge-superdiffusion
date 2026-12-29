module

public import Hubbard.CubicWord

/-!
# The complete cubic derivative at a fixed finite window

The new current may have any direction. Every old coordinate is summed
by parts independently. Noncommuting factors retain their original order.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {p : Model} {m : ℕ}
  {s : Finset ℤ} {t : Finset (OldSites m)} {G : OldSites m → Kernel}

def CoversOld (t : Finset (OldSites m)) (G : OldSites m → Kernel) : Prop :=
  ∀ x, G x ≠ 0 → x ∈ t ∧ ∀ i, move x i (-1) ∈ t

theorem move_product (i : Fin m) (u v : OldSites m → ChainAlg)
    (hu : ∀ x, u x ≠ 0 → x ∈ t ∧ move x i (-1) ∈ t) :
    ∑ x ∈ t, u x * v (move x i (-1)) = ∑ x ∈ t, u (move x i 1) * v x := by
  classical
  have cut (f g : OldSites m → ChainAlg) :
      ∑ x ∈ t, f x * g x = ∑ x ∈ t with f x ≠ 0, f x * g x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : f x = 0 <;> simp [h]
  have h₁ (x : OldSites m) : move (move x i (-1)) i 1 = x := by
    simpa only [neg_neg] using move_cancel x i (-1)
  rw [cut u (fun x => v (move x i (-1))),cut (fun x => u (move x i 1)) v]
  refine Finset.sum_bij' (fun x _ => move x i (-1)) (fun x _ => move x i 1) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨(hu x h).2,by simpa only [h₁] using h⟩
  · intro x hx
    have h := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨(hu _ h).1,h⟩
  · intro x _; exact h₁ x
  · intro x _; exact move_cancel x i 1
  · intro x _; rw [h₁]

def oldForward (G : OldSites m → Kernel) (i : Fin m) (x : OldSites m) :=
  G (move x i 1) - G x

theorem old_forward_sum (p : Model) (s : Finset ℤ) (ht : CoversOld t G)
    (b : Axis) (a : Fin m → Axis) (i : Fin m) :
    ∑ x ∈ t, orient b (primitive p s (G x)) *
      (spinWord p a (some i) (move x i (-1)) - spinWord p a (some i) x) =
    ∑ x ∈ t, orient b (primitive p s (oldForward G i x)) * spinWord p a (some i) x := by
  have h (x : OldSites m) (hx : orient b (primitive p s (G x)) ≠ 0) :
      x ∈ t ∧ move x i (-1) ∈ t := by
    have hn : G x ≠ 0 := by
      intro he
      exact hx (by rw [he,primitive_zero,map_zero])
    exact ⟨(ht x hn).1,(ht x hn).2 i⟩
  simp only [oldForward,primitive_sub,map_sub,mul_sub,sub_mul,Finset.sum_sub_distrib,
    move_product i (fun x => orient b (primitive p s (G x))) (spinWord p a (some i)) h]

def indexedPrimitive (p : Model) (s : Finset ℤ) (t : Finset (OldSites m))
    (G : OldSites m → Kernel) (b : Axis) (a : Fin m → Axis) :=
  ∑ x ∈ t, orient b (primitive p s (G x)) * spinWord p a none x

def indexedPair (p : Model) (s : Finset ℤ) (t : Finset (OldSites m))
    (G : OldSites m → Kernel) (b : Axis) (a : Fin m → Axis) :=
  ∑ x ∈ t, axisRecovered p s (G x) b * spinWord p a none x

def indexedResidual (p : Model) (s : Finset ℤ) (t : Finset (OldSites m))
    (G : OldSites m → Kernel) (b : Axis) (a : Fin m → Axis) :=
  ∑ x ∈ t, orient b (remainderOp p s (G x)) * spinWord p a none x

def indexedOld (p : Model) (s : Finset ℤ) (t : Finset (OldSites m))
    (G : OldSites m → Kernel) (b : Axis) (a : Fin m → Axis) :=
  ∑ i : Fin m, oldScale p • ∑ x ∈ t,
    orient b (primitive p s (oldForward G i x)) * spinWord p a (some i) x

theorem indexed_old_eq (p : Model) (s : Finset ℤ) (ht : CoversOld t G)
    (b : Axis) (a : Fin m → Axis) :
    ∑ x ∈ t, orient b (primitive p s (G x)) * wordDiff p a x =
      indexedOld p s t G b a := by
  simp only [wordDiff,Finset.mul_sum,mul_smul_comm]
  rw [Finset.sum_comm,indexedOld]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.smul_sum,old_forward_sum p s ht]

theorem indexed_derives (hh : p.h = 0) (hu : p.U ≠ 0) (ht : CoversOld t G)
    (hs : ∀ x, Covers s (G x)) (hG : ∀ x, Symmetric (G x))
    (b : Axis) (a : Fin m → Axis) :
    Derives p (indexedPrimitive p s t G b a)
      (indexedPair p s t G b a + indexedResidual p s t G b a + indexedOld p s t G b a) := by
  have h := Derives.sum t fun x _ =>
    (axis_replacement hh hu (hs x) (hG x) b).mul (word_derives hh a x)
  simp only [add_mul,Finset.sum_add_distrib,indexed_old_eq p s ht] at h
  exact h

end Hubbard.Line.Cubic
