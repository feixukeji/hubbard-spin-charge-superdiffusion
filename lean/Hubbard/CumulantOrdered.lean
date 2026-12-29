module

public import Hubbard.CumulantBound
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Spatial separation for ordered products

The order on the labels specifies the order of the factors in each
submoment and need not agree with their order in space. Only factors
on opposite sides of the split are ever commuted. The distinguished
first factor is already at the left, so no commutation rule for it is
needed.
-/

@[expose] public section
noncomputable section

open Finset
namespace Hubbard.Cumulant

variable {ι A : Type*} [LinearOrder ι] [NormedRing A] [NormOneClass A]
  {S P : Finset ι} {X : ι → A} {a : A} {φ : A → ℂ} {δ : ℝ}

def word (X : ι → A) (S : Finset ι) : A :=
  ((S.sort (· ≤ ·)).map X).prod

def ordered (φ : A → ℂ) (a : A) (X : ι → A) (S : Finset ι) : ℂ :=
  connected (fun T => φ (word X T)) (fun T => φ (a * word X T)) S

omit [NormOneClass A] in
@[simp] theorem word_empty (X : ι → A) : word X ∅ = 1 := by simp [word]

theorem norm_word_le (X : ι → A) (S : Finset ι) :
    ‖word X S‖ ≤ ∏ i ∈ S, ‖X i‖ := by
  refine (List.norm_prod_le ((S.sort (· ≤ ·)).map X)).trans_eq ?_
  rw [List.map_map, ← List.prod_toFinset _ (S.sort_nodup (· ≤ ·)), Finset.sort_toFinset]
  rfl

omit [NormOneClass A] in
theorem word_mem {M : Type*} [SetLike M A] [SubmonoidClass M A] {U : M}
    (hx : ∀ i ∈ S, X i ∈ U) : word X S ∈ U := by
  apply list_prod_mem
  intro z hz
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
  exact hx i ((S.mem_sort _).mp hi)

omit [NormOneClass A] in
theorem list_split (P : Finset ι) (X : ι → A) (l : List ι)
    (hc : ∀ i ∈ l, i ∈ P → ∀ j ∈ l, j ∉ P → Commute (X i) (X j)) :
    (l.map X).prod = ((l.filter (fun i => decide (i ∈ P))).map X).prod *
      ((l.filter (fun i => decide (i ∉ P))).map X).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h := ih (fun a ha hp b hb hq => hc a (List.mem_cons_of_mem _ ha) hp b
      (List.mem_cons_of_mem _ hb) hq)
    by_cases hi : i ∈ P
    · simp [hi,h,mul_assoc]
    · have hcomm : Commute (X i) (((l.filter (fun j => decide (j ∈ P))).map X).prod) := by
        apply Commute.list_prod_right
        intro z hz
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
        obtain ⟨hjl,hjp⟩ := List.mem_filter.mp hj
        exact (hc j (List.mem_cons_of_mem _ hjl) (of_decide_eq_true hjp) i
          (List.mem_cons_self ..) hi).symm
      simp [hi,h,← mul_assoc,hcomm.eq]

omit [NormOneClass A] in
theorem word_split (hc : ∀ i ∈ S ∩ P, ∀ j ∈ S \ P, Commute (X i) (X j)) :
    word X S = word X (S ∩ P) * word X (S \ P) := by
  have h₁ : (S ∩ P).sort (· ≤ ·) = (S.sort (· ≤ ·)).filter (fun i => decide (i ∈ P)) := by
    apply (S ∩ P).sortedLT_sort.pairwise.eq_of_mem_iff
      (S.sortedLT_sort.pairwise.sublist (List.filter_sublist))
    simp
  have h₂ : (S \ P).sort (· ≤ ·) = (S.sort (· ≤ ·)).filter (fun i => decide (i ∉ P)) := by
    apply (S \ P).sortedLT_sort.pairwise.eq_of_mem_iff
      (S.sortedLT_sort.pairwise.sublist (List.filter_sublist))
    simp
  rw [word, word, word, h₁, h₂]
  exact list_split P X _ fun i hi hp j hj hq => hc i
    (mem_inter.mpr ⟨(S.mem_sort _).mp hi,hp⟩) j (mem_sdiff.mpr ⟨(S.mem_sort _).mp hj,hq⟩)

theorem norm_ordered (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (a : A) (X : ι → A) (S : Finset ι) :
    ‖ordered φ a X S‖ ≤ cost S.card * (‖a‖ * ∏ i ∈ S, ‖X i‖) := by
  apply norm_connected (norm_nonneg a) (fun i => norm_nonneg (X i))
  · exact fun T _ => (hφ _).trans (norm_word_le X T)
  · exact fun T _ => (hφ _).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_word_le X T) (norm_nonneg a)))

theorem ordered_split {M : Type*} [SetLike M A] [SubmonoidClass M A] {U V : M}
    (h1 : φ 1 = 1) (hφ : ∀ x, ‖φ x‖ ≤ ‖x‖) (hδ : 0 ≤ δ)
    (hcov : ∀ x ∈ U, ∀ y ∈ V, ‖φ (x*y) - φ x * φ y‖ ≤ δ * (‖x‖ * ‖y‖))
    (ha : a ∈ U) (hP : ¬ S ⊆ P)
    (hx : ∀ i ∈ S ∩ P, X i ∈ U) (hy : ∀ i ∈ S \ P, X i ∈ V)
    (hc : ∀ i ∈ S ∩ P, ∀ j ∈ S \ P, Commute (X i) (X j)) :
    ‖ordered φ a X S‖ ≤ cost S.card * (δ * (‖a‖ * ∏ i ∈ S, ‖X i‖)) := by
  have hsplit (T : Finset ι) (ht : T ⊆ S) :
      word X T = word X (T ∩ P) * word X (T \ P) ∧ word X (T ∩ P) ∈ U ∧
      word X (T \ P) ∈ V := by
    have hl : T ∩ P ⊆ S ∩ P := fun _ h =>
      mem_inter.mpr ⟨ht (mem_inter.mp h).1, (mem_inter.mp h).2⟩
    have hr : T \ P ⊆ S \ P := fun _ h =>
      mem_sdiff.mpr ⟨ht (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    exact ⟨word_split fun i hi j hj => hc i (hl hi) j (hr hj),
      word_mem fun i hi => hx i (hl hi), word_mem fun i hi => hy i (hr hi)⟩
  refine norm_connected_of_split (norm_nonneg a) (fun i => norm_nonneg (X i))
    hδ (by rw [word_empty,h1]) hP ?_ ?_ ?_ ?_
  · exact fun T _ => (hφ _).trans (norm_word_le X T)
  · exact fun T _ => (hφ _).trans ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left (norm_word_le X T) (norm_nonneg a)))
  · intro T ht
    obtain ⟨he,hl,hr⟩ := hsplit T ht
    rw [he]
    refine (hcov _ hl _ hr).trans (mul_le_mul_of_nonneg_left ?_ hδ)
    exact (mul_le_mul (norm_word_le X _) (norm_word_le X _) (norm_nonneg _)
      (prod_nonneg fun _ _ => norm_nonneg _)).trans_eq
        (prod_inter_mul_prod_sdiff T P (fun i => ‖X i‖))
  · intro T ht
    obtain ⟨he,hl,hr⟩ := hsplit T ht
    rw [he, ← mul_assoc]
    refine (hcov _ (mul_mem ha hl) _ hr).trans (mul_le_mul_of_nonneg_left ?_ hδ)
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (norm_word_le X _) (norm_word_le X _) (norm_nonneg _)
        (prod_nonneg fun _ _ => norm_nonneg _)).trans_eq
          (prod_inter_mul_prod_sdiff T P (fun i => ‖X i‖))) (norm_nonneg a)

end Hubbard.Cumulant