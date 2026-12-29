module

public import Hubbard.RingWickOrder

/-!
# Ordered leading terms for positive degrees

In a leading block the total degree is two. This gives either a single
degree-two label or two degree-one labels. The order within each factor
of the recursion is inherited from the original word.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open Finset Cumulant

variable {k : ℕ} {A : Type*} [NormedRing A]
  {φ : A → ℂ} {X Y : Fin k → A} {s : Finset (Fin k)}

/-- The ordered degree-two blocks, including singleton expectations.
Any label of degree greater than two makes the leading term vanish. -/
def Leading (φ : A → ℂ) (X : Fin k → A) (d : Fin k → ℕ) : Finset (Fin k) → ℂ :=
  Finset.strongInduction (p := fun _ => ℂ) fun s ih =>
    if hs : s.Nonempty then
      let a := s.min' hs
      let U := s.erase a
      if d a = 2 then φ (X a) * ih U (erase_ssubset (min'_mem s hs))
      else if d a = 1 then
        ∑ j ∈ U with d j = 1, φ (X a * X j) * ih (U.erase j)
          (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset (min'_mem s hs)))
      else 0
    else 1

@[simp] theorem Leading_empty (φ : A → ℂ) (X : Fin k → A) (d : Fin k → ℕ) :
    Leading φ X d ∅ = 1 := by
  rw [Leading,Finset.strongInduction_eq,dite_eq_right Finset.not_nonempty_empty]

theorem Leading_step (φ : A → ℂ) (X : Fin k → A) (d : Fin k → ℕ) (hs : s.Nonempty) :
    let a := s.min' hs
    let U := s.erase a
    Leading φ X d s =
      if d a = 2 then φ (X a) * Leading φ X d U
      else if d a = 1 then
        ∑ j ∈ U with d j = 1, φ (X a * X j) * Leading φ X d (U.erase j)
      else 0 := by
  rw [Leading,Finset.strongInduction_eq,dite_eq_left hs]

theorem Leading_congr (φ : A → ℂ) (d : Fin k → ℕ) (h : ∀ i ∈ s, X i = Y i) :
    Leading φ X d s = Leading φ Y d s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp
    have ha := min'_mem s hs
    rw [Leading_step φ X d hs,Leading_step φ Y d hs]
    split
    · rw [h _ ha,ih _ (erase_ssubset ha) (fun i hi => h i (mem_erase.mp hi).2)]
    split
    · refine sum_congr rfl fun j hj => ?_
      have ht := Finset.ssubset_of_subset_of_ssubset (erase_subset j _) (erase_ssubset ha)
      rw [h _ ha,h _ (mem_erase.mp (mem_filter.mp hj).1).2,ih _ ht (fun i hi => h i (ht.1 hi))]
    · rfl

namespace RingLeading

def blockDegree (d : Fin k → ℕ) (a : Fin k) (t : Finset (Fin k)) :=
  d a + ∑ i ∈ t, d i

theorem card_le_sum {d : Fin k → ℕ} (hd : ∀ i ∈ s, 0 < d i) :
    s.card ≤ ∑ i ∈ s, d i := by
  simpa using sum_le_sum (s := s) (f := fun _ => 1) (g := d) hd

theorem leading_blocks {d : Fin k → ℕ} (hs : s.Nonempty) (hd : ∀ i ∈ s, 0 < d i)
    (hz : d (s.min' hs) = 1 → φ (X (s.min' hs)) = 0) :
    let a := s.min' hs
    let U := s.erase a
    Leading φ X d s = ∑ t ∈ U.powerset,
      if blockDegree d a t = 2 then ordered φ (X a) X t * Leading φ X d (U \ t) else 0 := by
  let a := s.min' hs
  let U := s.erase a
  have ha : 0 < d a := hd _ (min'_mem s hs)
  have ht (t) (h : t ∈ U.powerset) : t.card ≤ ∑ i ∈ t, d i :=
    card_le_sum fun i hi => hd i (mem_erase.mp (mem_powerset.mp h hi)).2
  dsimp only
  rw [Leading_step φ X d hs,← sum_filter]
  by_cases h₂ : d a = 2
  · have he : U.powerset.filter (fun t => blockDegree d a t = 2) = {∅} := by
      ext t
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hu,hb⟩
        have := ht t hu
        unfold blockDegree at hb
        exact card_eq_zero.mp (by omega)
      · rintro rfl
        simp [blockDegree,h₂]
    rw [ite_eq_left h₂,he,sum_singleton,ordered_empty,sdiff_empty]
  rw [ite_eq_right h₂]
  by_cases h₁ : d a = 1
  · rw [ite_eq_left h₁]
    refine sum_bij (fun j _ => {j}) ?_ ?_ ?_ ?_
    · intro j hj
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hj),
        by rw [blockDegree,sum_singleton,hj',h₁]⟩
    · exact fun _ _ _ _ he => singleton_injective he
    · intro t h
      obtain ⟨hu,hb⟩ := mem_filter.mp h
      have hle := ht t hu
      change d a + ∑ i ∈ t, d i = 2 at hb
      have hne : t ≠ ∅ := by rintro rfl; simp [h₁] at hb
      have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
      obtain ⟨j,rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
      rw [sum_singleton] at hb
      exact ⟨j,mem_filter.mpr ⟨singleton_subset_iff.mp (mem_powerset.mp hu),by omega⟩,rfl⟩
    · intro j _
      rw [ordered_one (hz h₁),sdiff_singleton_eq_erase]
  rw [ite_eq_right h₁]
  symm
  refine sum_eq_zero fun t h => ?_
  have hb : d a + ∑ i ∈ t, d i = 2 := (mem_filter.mp h).2
  omega

/-- The Boolean tracks subtraction of the leading term. After a block
of degree at least three only the full complementary moment remains. -/
def residual (φ : A → ℂ) (X : Fin k → A) (d : Fin k → ℕ) (s : Finset (Fin k)) (b : Bool) :=
  φ (word X s) - if b then Leading φ X d s else 0

def keep (b : Bool) (m : ℕ) : Bool := if m = 2 then b else false

theorem residual_congr (φ : A → ℂ) (d : Fin k → ℕ) (b : Bool) (h : ∀ i ∈ s, X i = Y i) :
    residual φ X d s b = residual φ Y d s b := by
  rw [residual,residual,word_congr h,Leading_congr φ d h]

theorem residual_step {d : Fin k → ℕ} (hφ : φ 1 = 1) (hs : s.Nonempty)
    (hd : ∀ i ∈ s, 0 < d i) (hz : d (s.min' hs) = 1 → φ (X (s.min' hs)) = 0)
    (b : Bool) :
    let a := s.min' hs
    let U := s.erase a
    residual φ X d s b = ∑ t ∈ U.powerset, ordered φ (X a) X t *
      residual φ X d (U \ t) (keep b (blockDegree d a t)) := by
  let a := s.min' hs
  let U := s.erase a
  have hm : φ (word X s) =
      ∑ t ∈ U.powerset, ordered φ (X a) X t * φ (word X (U \ t)) := by
    rw [RingWick.word_min X hs]
    exact (reconstruct (m := fun t => φ (word X t)) (by rw [word_empty,hφ])
      (fun t => φ (X a * word X t)) U).symm
  have hl := leading_blocks hs hd hz
  dsimp only at hl ⊢
  cases b
  · simp [residual,keep,hm,U,a]
  · rw [residual,ite_eq_left rfl,hm,hl,← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : blockDegree d (s.min' hs) t = 2 <;> simp [ht,residual,keep,mul_sub,U,a]

end RingLeading
end Hubbard.Line
