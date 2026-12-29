module

public import Hubbard.CubicWordSum

/-!
# Cubic primitive and derivative in the many-block basis

The counterterm is absorbed into the colon triples before differentiation
of any old spin. This also applies to a difference of kernels.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {p : Model} {G : Kernel}

theorem ordered_sub_swap (hG : Symmetric G) (i j k : ℤ) :
    ordered G i j k - ordered G j i k = sign i j * G i j k := by
  by_cases h : i < j
  · simp [ordered,sign,h,not_lt.mpr h.le]
  by_cases h' : j < i
  · simp [ordered,sign,h,h',hG.swap j i k]
  · simp [ordered,sign,h,h']

theorem counter_triple (s : Finset ℤ) (hG : Symmetric G) (g : ℤ → ℂ) :
    counter s G g =
      ∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s,
        ordered G i j k • (g (k-j) • spinAxis .x i - g (k-i) • spinAxis .x j) := by
  unfold counter L
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [smul_sub,Finset.sum_sub_distrib]
  have he : (∑ i ∈ s, ∑ j ∈ s, ordered G i j k • g (k-i) • spinAxis .x j) =
      ∑ i ∈ s, ∑ j ∈ s, ordered G j i k • g (k-j) • spinAxis .x i :=
    Finset.sum_comm
  rw [he]
  simp only [← Finset.sum_sub_distrib,← sub_smul,← sub_mul,ordered_sub_swap hG,smul_smul]

theorem primitive_triples (hh : p.h = 0) (s : Finset ℤ) (hG : Symmetric G) :
    triple s G - counter s G (densityPair p .spin) =
      ∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, ordered G i j k • spinTriple hh i j k := by
  rw [triple,counter_triple s hG]
  simp only [← Finset.sum_sub_distrib,← smul_sub]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [spinTriple_eq hh h]
  · simp [ordered,h]

theorem reduced_triples (hh : p.h = 0) (s : Finset ℤ) (G : Kernel) :
    reduced s G (densityPair p .spin) =
      ∑ k ∈ s, ∑ x ∈ s, ∑ y ∈ s, off G x y k • jsTriple hh k x y := by
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y = x ∨ y = x+1
  · simp only [off,ite_eq_left h,zero_smul]
  · rw [jsTriple_eq hh (not_or.mp h).1 (not_or.mp h).2]

theorem second_triples (hh : p.h = 0) (s : Finset ℤ) (G : Kernel) :
    second s G = ∑ x ∈ s, ∑ i ∈ s, ∑ j ∈ s,
      (if i < j then diff G x i j else 0) • lastTriple hh i j x := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [lastTriple_eq hh h]
  · simp only [ite_eq_right h,zero_smul]

theorem primitive_colon (hh : p.h = 0) (s : Finset ℤ) (hG : Symmetric G) :
    primitive p s G = scale p •
      ((∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, ordered G i j k • spinTriple hh i j k) +
        (p.U:ℂ)⁻¹ • ∑ k ∈ s, ∑ x ∈ s, F G x k • colon₂ (jBlock p .z x) (sBlock hh .y k)) := by
  rw [primitive,raw,primitive_triples hh s hG,correction]
  simp only [jSpin_colon hh]

theorem residual_colon (hh : p.h = 0) (s : Finset ℤ) (G : Kernel) :
    remainderOp p s G = scale p •
      ((∑ k ∈ s, ∑ x ∈ s, ∑ y ∈ s, off G x y k • jsTriple hh k x y) +
       (∑ x ∈ s, ∑ i ∈ s, ∑ j ∈ s,
        (if i < j then diff G x i j else 0) • lastTriple hh i j x) +
       (p.U:ℂ)⁻¹ •
        ((∑ k ∈ s, ∑ x ∈ s, (F G x k-F G (x+1) k) • colon₂ (kBlock hh x) (sBlock hh .y k)) +
         ∑ k ∈ s, ∑ x ∈ s, (F G x (k+1)-F G x k) • colon₂ (jBlock p .z x) (jBlock p .y k))) := by
  rw [remainderOp,residual,reduced_triples hh,second_triples hh,bondDiff,lastDiff]
  simp only [kSpin_colon hh,jCurrent_colon hh]

end Hubbard.Line.Cubic
