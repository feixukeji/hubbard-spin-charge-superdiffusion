module

public import Hubbard.RingLeading

/-!
# Leading blocks with a distinguished total current

The current is always on the left. Vanishing of its expectation and
of its overlaps with degree-one factors removes blocks of degree below
two. At degree two the ordered cumulant is the full current moment.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open Finset Cumulant

variable {k : ℕ} {A : Type*} [NormedRing A]

def LeadingCurrent (φ : A → ℂ) (Jₜ : A) (X : Fin k → A) (d : Fin k → ℕ) : ℂ :=
  ∑ t ∈ (univ : Finset (Fin k)).powerset with (∑ i ∈ t, d i) = 2,
    φ (Jₜ * word X t) * Leading φ X d (univ \ t)

namespace RingLeadingCurrent
open RingLeading

variable {φ : A → ℂ} {Jₜ : A} {X : Fin k → A} {d : Fin k → ℕ}

theorem ordered_small (hd : ∀ i, 0 < d i) (h₀ : φ Jₜ = 0)
    (h₁ : ∀ i, d i = 1 → φ (Jₜ * X i) = 0)
    {t : Finset (Fin k)} (ht : ∑ i ∈ t, d i < 2) :
    ordered φ Jₜ X t = 0 := by
  rcases t.eq_empty_or_nonempty with rfl|hne
  · rw [ordered_empty,h₀]
  have hle := card_le_sum (s := t) (d := d) fun i _ => hd i
  have hpos := card_pos.mpr hne
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
  rw [sum_singleton] at ht
  rw [ordered_one h₀,h₁ i (by have := hd i; omega)]

theorem ordered_two (hd : ∀ i, 0 < d i) (h₀ : φ Jₜ = 0)
    (h₁ : ∀ i, d i = 1 → φ (Jₜ * X i) = 0)
    {t : Finset (Fin k)} (ht : ∑ i ∈ t, d i = 2) :
    ordered φ Jₜ X t = φ (Jₜ * word X t) := by
  rw [ordered_step,sub_eq_self]
  refine sum_eq_zero fun v hv => ?_
  have h := mem_ssubsets.mp hv
  have hpos := sum_pos (f := d) (fun i _ => hd i) (sdiff_nonempty.mpr h.2)
  have he := sum_sdiff (f := d) h.1
  rw [ordered_small hd h₀ h₁ (show ∑ i ∈ v, d i < 2 by omega),zero_mul]

theorem current_step (hφ : φ 1 = 1) (hd : ∀ i, 0 < d i) (h₀ : φ Jₜ = 0)
    (h₁ : ∀ i, d i = 1 → φ (Jₜ * X i) = 0) :
    φ (Jₜ * word X univ) - LeadingCurrent φ Jₜ X d =
      ∑ t ∈ (univ : Finset (Fin k)).powerset, ordered φ Jₜ X t *
        RingLeading.residual φ X d (univ \ t) (keep true (∑ i ∈ t, d i)) := by
  have h : φ (Jₜ * word X univ) =
      ∑ t ∈ (univ : Finset (Fin k)).powerset, ordered φ Jₜ X t * φ (word X (univ \ t)) :=
    (reconstruct (m := fun t => φ (word X t)) (by rw [word_empty,hφ])
      (fun t => φ (Jₜ * word X t)) univ).symm
  rw [h,LeadingCurrent,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases ht : (∑ i ∈ t, d i) = 2
  · rw [ordered_two hd h₀ h₁ ht]
    simp [RingLeading.residual,keep,ht,mul_sub]
  · simp [RingLeading.residual,keep,ht]

/-- Relabelling the non-current positions by `Fin.succ` preserves each
ordered subword, including when the subword omits some labels. -/
theorem word_succ {Y : Fin (k+1) → A} (h : ∀ i, Y i.succ = X i) (t : Finset (Fin k)) :
    word Y (t.map (Fin.succEmb k)) = word X t := by
  have he := Finset.map_sort (Fin.succEmb k) t (· ≤ ·) (· ≤ ·)
    (fun i _ j _ => (Fin.succ_le_succ_iff).symm)
  have hf : Y ∘ (Fin.succEmb k) = X := funext h
  rw [word,word,← he,List.map_map,hf]

theorem ordered_succ (φ : A → ℂ) (J : A) {Y : Fin (k+1) → A}
    (h : ∀ i, Y i.succ = X i) (t : Finset (Fin k)) :
    ordered φ J Y (t.map (Fin.succEmb k)) = ordered φ J X t := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rw [ordered_step,ordered_step φ J X,word_succ h]
    refine congrArg (_ - ·) (Eq.symm ?_)
    refine sum_bij (fun v _ => v.map (Fin.succEmb k)) ?_ ?_ ?_ ?_
    · intro v hv
      exact mem_ssubsets.mpr (map_ssubset_map.mpr (mem_ssubsets.mp hv))
    · exact fun _ _ _ _ he => map_injective _ he
    · intro u hu
      have ht := mem_ssubsets.mp hu
      obtain ⟨v,_,rfl⟩ := subset_map_iff.mp ht.1
      exact ⟨v,mem_ssubsets.mpr (map_ssubset_map.mp ht),rfl⟩
    · intro v hv
      rw [ih v (mem_ssubsets.mp hv),← Finset.map_sdiff,word_succ h]

end RingLeadingCurrent
end Hubbard.Line
