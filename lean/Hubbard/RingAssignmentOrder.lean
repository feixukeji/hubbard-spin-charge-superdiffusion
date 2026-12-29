module

public import Hubbard.RingAssignmentFiber

/-!
# Choosing the first block of a leading term

The least position is either the sole label of a degree-two singleton
or the earlier label of an ordered pair. The factors inside each block
are kept in their original order, without commutation or centring.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.RingAssignment
open Finset Cumulant

variable {k : ℕ} {A : Type*} [NormedRing A]
  {s : Finset (Fin k)} {d : Fin k → ℕ}

theorem leading_first (φ : A → ℂ) (X : Fin k → A) (hd : ∀ i, 0 < d i) (hs : s.Nonempty) :
    Leading φ X d s = ∑ t ∈ blocks d s,
      (if s.min' hs ∈ t then φ (word X t) else 0) * Leading φ X d (s \ t) := by
  let a := s.min' hs
  let T := (blocks d s).filter (fun t => a ∈ t)
  have ha : a ∈ s := min'_mem s hs
  have hpos := hd a
  have hmem (t) : t ∈ T ↔ (t ⊆ s ∧ (∑ i ∈ t, d i) = 2) ∧ a ∈ t := by
    unfold T
    rw [mem_filter,mem_blocks]
  have hrest (t) (ht : t ∈ T) : (∑ i ∈ t.erase a, d i) + d a = 2 := by
    obtain ⟨⟨_,hw⟩,hat⟩ := (hmem t).mp ht
    rw [sum_erase_add _ _ hat,hw]
  have hsize (t : Finset (Fin k)) : t.card ≤ ∑ i ∈ t, d i :=
    RingLeading.card_le_sum fun i _ => hd i
  simp only [ite_mul,zero_mul,← sum_filter]
  change _ = ∑ t ∈ T, φ (word X t) * Leading φ X d (s \ t)
  rw [Leading_step φ X d hs]
  by_cases h₂ : d a = 2
  · have hT : T = {{a}} := by
      ext t
      rw [mem_singleton]
      constructor
      · intro ht
        have hw := hrest t ht
        have := hsize (t.erase a)
        have he : t.erase a = ∅ := card_eq_zero.mp (by omega)
        have h := insert_erase ((hmem t).mp ht).2
        rw [he] at h
        exact h.symm
      · rintro rfl
        exact (hmem _).mpr ⟨⟨singleton_subset_iff.mpr ha,by rw [sum_singleton,h₂]⟩,
          mem_singleton_self _⟩
    rw [ite_eq_left h₂,hT,sum_singleton,word_singleton,sdiff_singleton_eq_erase]
  rw [ite_eq_right h₂]
  by_cases h₁ : d a = 1
  · rw [ite_eq_left h₁]
    let U := (s.erase a).filter (fun j => d j = 1)
    have hne (j) (hj : j ∈ U) : a ∉ ({j} : Finset (Fin k)) :=
      fun h => (mem_erase.mp (mem_filter.mp hj).1).1 (mem_singleton.mp h).symm
    refine sum_bij (fun j _ => insert a {j}) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := mem_filter.mp hj
      exact (hmem _).mpr ⟨⟨insert_subset ha (singleton_subset_iff.mpr (mem_erase.mp hj'.1).2),
        by rw [sum_insert (hne j hj),sum_singleton,h₁,hj'.2]⟩,mem_insert_self ..⟩
    · intro i hi j hj he
      have h := congrArg (fun t : Finset (Fin k) => t.erase a) he
      rw [erase_insert (hne i hi),erase_insert (hne j hj)] at h
      exact singleton_injective h
    · intro t ht
      obtain ⟨⟨hts,_⟩,hat⟩ := (hmem t).mp ht
      have hw := hrest t ht
      have hsum : (∑ i ∈ t.erase a, d i) = 1 := by omega
      have hn : t.erase a ≠ ∅ := by
        intro he
        rw [he,sum_empty] at hsum
        contradiction
      have hcard := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
      have := hsize (t.erase a)
      obtain ⟨j,hj⟩ := card_eq_one.mp (show (t.erase a).card = 1 by omega)
      have hm := mem_erase.mp (show j ∈ t.erase a by rw [hj]; exact mem_singleton_self _)
      rw [hj,sum_singleton] at hsum
      exact ⟨j,mem_filter.mpr ⟨mem_erase.mpr ⟨hm.1,hts hm.2⟩,hsum⟩,
        by rw [← hj,insert_erase hat]⟩
    · intro j hj
      have haj : a ≤ j := min'_le s j (mem_erase.mp (mem_filter.mp hj).1).2
      have hw : word X (insert a {j}) = X a * X j := by
        rw [word,sort_insert _ (fun i hi => (mem_singleton.mp hi).symm ▸ haj) (hne j hj),
          sort_singleton]
        simp
      rw [hw,sdiff_insert,sdiff_singleton_eq_erase,erase_right_comm]
  rw [ite_eq_right h₁]
  symm
  refine sum_eq_zero fun t ht => ?_
  have := hrest t ht
  omega

end Hubbard.Line.RingAssignment
