module

public import Hubbard.CumulantOrdered

/-!
# Expansion of a single position of an ordered cumulant

The sum is inserted without permuting any factors. In each term of the
recursion the designated position appears in exactly one subword.
-/

@[expose] public section
noncomputable section
open Finset
namespace Hubbard.Cumulant

variable {ι A J : Type*} [LinearOrder ι] [NormedRing A]
  {a : A} {φ : A → ℂ} {X Y : ι → A} {S : Finset ι}
  {U : Finset J} {F : J → ι → A} {i : ι}

theorem list_map_eq {l : List ι} (h : ∀ j ∈ l, X j = Y j) :
    l.map X = l.map Y := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons,List.map_cons,h j List.mem_cons_self,
      ih (fun k hk => h k (List.mem_cons_of_mem _ hk))]

theorem word_congr (h : ∀ i ∈ S, X i = Y i) : word X S = word Y S := by
  unfold word
  rw [list_map_eq (Y := Y) (fun i hi => h i ((S.mem_sort _).mp hi))]

theorem list_prod_expand {l : List ι} (hl : l.Nodup) (hi : i ∈ l)
    (hs : X i = ∑ t ∈ U, F t i)
    (he : ∀ t ∈ U, ∀ j, j ≠ i → X j = F t j) :
    (l.map X).prod = ∑ t ∈ U, (l.map (F t)).prod := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons,List.prod_cons]
    by_cases h : j = i
    · subst j
      rw [hs,sum_mul]
      refine sum_congr rfl fun t ht => ?_
      rw [list_map_eq (Y := F t) (fun k hk => he t ht k (fun e => hj (e ▸ hk)))]
    · rw [ih hl ((List.mem_cons.mp hi).resolve_left (Ne.symm h)),mul_sum]
      exact sum_congr rfl fun t ht => by rw [he t ht j h]

theorem word_expand (hi : i ∈ S) (hs : X i = ∑ t ∈ U, F t i)
    (he : ∀ t ∈ U, ∀ j, j ≠ i → X j = F t j) :
    word X S = ∑ t ∈ U, word (F t) S :=
  list_prod_expand (S.sort_nodup _) ((S.mem_sort _).mpr hi) hs he

theorem ordered_step (φ : A → ℂ) (a : A) (X : ι → A) (S : Finset ι) :
    ordered φ a X S = φ (a * word X S) -
      ∑ T ∈ S.ssubsets, ordered φ a X T * φ (word X (S \ T)) :=
  connected_eq _ _ _

theorem ordered_congr (φ : A → ℂ) (a : A) (h : ∀ i ∈ S, X i = Y i) :
    ordered φ a X S = ordered φ a Y S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [ordered_step,ordered_step φ a Y,word_congr h]
    refine congrArg (_ - ·) (sum_congr rfl fun T ht => ?_)
    have hT := mem_ssubsets.mp ht
    rw [ih T hT (fun i hi => h i (hT.1 hi)),
      word_congr (X := X) (Y := Y) (fun i hi => h i (mem_sdiff.mp hi).1)]

theorem ordered_expand (a : A) (hφ : ∀ g : J → A, φ (∑ t ∈ U, g t) = ∑ t ∈ U, φ (g t))
    (hi : i ∈ S) (hs : X i = ∑ t ∈ U, F t i)
    (he : ∀ t ∈ U, ∀ j, j ≠ i → X j = F t j) :
    ordered φ a X S = ∑ t ∈ U, ordered φ a (F t) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rw [ordered_step,word_expand hi hs he,mul_sum,hφ]
    simp_rw [ordered_step φ a _ S]
    rw [sum_sub_distrib,sum_comm (s := U) (t := S.ssubsets)]
    refine congrArg (_ - ·) (sum_congr rfl fun T ht => ?_)
    by_cases h : i ∈ T
    · rw [ih T (mem_ssubsets.mp ht) h,sum_mul]
      exact sum_congr rfl fun t ht => by
        rw [word_congr (Y := F t) (fun j hj =>
          he t ht j (fun e => (mem_sdiff.mp hj).2 (e.symm ▸ h)))]
    · rw [word_expand (mem_sdiff.mpr ⟨hi,h⟩) hs he,hφ,mul_sum]
      exact sum_congr rfl fun t ht => by
        rw [ordered_congr φ a (Y := F t) (fun j hj => he t ht j (fun e => h (e ▸ hj)))]

theorem word_const (a : A) (S : Finset ι) : word (fun _ => a) S = a ^ S.card := by
  simp [word,List.map_const',List.prod_replicate]

end Hubbard.Cumulant
