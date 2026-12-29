module

public import Hubbard.CubicReplacement

/-!
# Summation by parts at any old spin

The prefix and suffix of the old word stay in place. Only the coefficient
kernel changes, by the forward difference at the marked coordinate.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic

variable {p : Model} {s : Finset ℤ} {G H : Kernel}

theorem old_append (b : ℂ) (u v : Word) :
    old b (u ++ v) = old b u * old b v := by
  induction u with
  | nil => simp [old]
  | cons head u ih =>
    obtain ⟨a,i⟩ := head
    simp only [List.cons_append,old,ih,mul_assoc]

theorem oldDiff_append (b : ℂ) (u v : Word) :
    oldDiff b (u ++ v) = oldDiff b u * old b v + old b u * oldDiff b v := by
  induction u with
  | nil => simp [oldDiff,old]
  | cons head u ih =>
    obtain ⟨a,i⟩ := head
    simp only [List.cons_append,oldDiff,old,ih,old_append,mul_add,add_mul,mul_assoc]
    abel

theorem oldDiff_mark (b : ℂ) (u v : Word) (a : Axis) (x : ℤ) :
    oldDiff b (u ++ (a,x)::v) =
      oldDiff b u * (b • spinAxis a x) * old b v +
      old b u * (b • (currentAxis a (x-1)-currentAxis a x)) * old b v +
      old b u * (b • spinAxis a x) * oldDiff b v := by
  rw [oldDiff_append, oldDiff, old]
  simp only [mul_add,mul_assoc,add_assoc]

theorem Symmetric.sub (hg : Symmetric G) (hh : Symmetric H) : Symmetric (G-H) := by
  constructor
  · intro i j k
    simp only [Pi.sub_apply,hg.swap i j k,hh.swap i j k]
  · intro i j k
    simp only [Pi.sub_apply,hg.cycle i j k,hh.cycle i j k]

theorem Covers.sub (hg : Covers s G) (hh : Covers s H) : Covers s (G-H) := by
  intro i j k h
  by_cases h' : G i j k = 0
  · exact hh i j k (fun hz => h (by simp [h',hz]))
  · exact hg i j k h'

theorem ordered_sub (G H : Kernel) (i j k : ℤ) :
    ordered (G-H) i j k = ordered G i j k - ordered H i j k := by
  by_cases h : i < j <;> simp [ordered,h]

theorem primitive_sub (p : Model) (s : Finset ℤ) (G H : Kernel) :
    primitive p s (G-H) = primitive p s G - primitive p s H := by
  simp only [primitive,raw,triple,counter,correction,L,F,ordered_sub,
    Pi.sub_apply,sub_smul,mul_sub,sub_mul,Finset.sum_sub_distrib,smul_sub,smul_add]
  abel

theorem primitive_zero (p : Model) (s : Finset ℤ) :
    primitive p s 0 = 0 := by
  simpa only [sub_self] using primitive_sub p s 0 0

/-- The version of the shift identity for operator-valued coefficients,
with no commutativity assumptions. -/
theorem shift_product {t : Finset ℤ} (u v : ℤ → ChainAlg)
    (hu : ∀ x, u x ≠ 0 → x ∈ t ∧ x-1 ∈ t) :
    ∑ x ∈ t, u x * v (x-1) = ∑ x ∈ t, u (x+1) * v x := by
  classical
  have cut (f g : ℤ → ChainAlg) :
      ∑ i ∈ t, f i * g i = ∑ i ∈ t with f i ≠ 0, f i * g i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : f i = 0 <;> simp [hi]
  rw [cut u (fun i => v (i-1)), cut (fun i => u (i+1)) v]
  refine Finset.sum_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨(hu i h).2, by simpa using h⟩
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨(hu (i+1) h).1,h⟩
  · intro i _; simp
  · intro i _; simp
  · intro i _; simp

def markedCurrent (b : ℂ) (u v : Word) (a : Axis) (i : ℤ) :=
  old b u * (b • currentAxis a i) * old b v

def markedDiff (b : ℂ) (u v : Word) (a : Axis) (i : ℤ) :=
  old b u * (b • (currentAxis a (i-1)-currentAxis a i)) * old b v

/-- The contribution of the derivative at an arbitrary marked old site.
The factor B_abs^(-1/2) multiplies the current at that site. -/
theorem old_summation (p : Model) (s : Finset ℤ) {t : Finset ℤ}
    (G : ℤ → Kernel) (hG : ∀ i, G i ≠ 0 → i ∈ t ∧ i-1 ∈ t)
    (u v : Word) (a : Axis) :
    ∑ i ∈ t, primitive p s (G i) * markedDiff (oldScale p) u v a i =
    ∑ i ∈ t, primitive p s (G (i+1)-G i) * markedCurrent (oldScale p) u v a i := by
  have h (i : ℤ) : markedDiff (oldScale p) u v a i =
      markedCurrent (oldScale p) u v a (i-1) - markedCurrent (oldScale p) u v a i := by
    rw [markedDiff,markedCurrent,markedCurrent,smul_sub,mul_sub,sub_mul]
  have he (i : ℤ) (hi : primitive p s (G i) ≠ 0) : i ∈ t ∧ i-1 ∈ t :=
    hG i (fun h' => hi (by rw [h',primitive_zero]))
  simp only [h,primitive_sub,sub_mul,mul_sub,Finset.sum_sub_distrib,
    shift_product (fun i => primitive p s (G i)) (markedCurrent (oldScale p) u v a) he]

end Hubbard.Line.Cubic
