module

public import Hubbard.CumulantLow
public import Hubbard.RingCumulantSum

/-!
# Wick recursion in the original order of a word

The first label of each remaining subword is paired with a later label.
The two-point factors need not be symmetric. In the cumulant reconstruction
we continue subtracting pairings only while every removed block is a pair.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line
open Finset Cumulant

variable {ι A : Type*} [LinearOrder ι] [NormedRing A]
  {φ : A → ℂ} {X Y : ι → A} {s : Finset ι}

/-- Ordered Gaussian pairing expression, with empty product one. -/
def Wick (φ : A → ℂ) (X : ι → A) : Finset ι → ℂ :=
  Finset.strongInduction (p := fun _ => ℂ) fun s ih =>
    if hs : s.Nonempty then
      let i := s.min' hs
      ∑ j ∈ s.erase i, φ (X i * X j) *
        ih ((s.erase i).erase j)
          (Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset (min'_mem s hs)))
    else 1

@[simp] theorem Wick_empty (φ : A → ℂ) (X : ι → A) : Wick φ X ∅ = 1 := by
  rw [Wick,Finset.strongInduction_eq,dite_eq_right Finset.not_nonempty_empty]

theorem Wick_step (φ : A → ℂ) (X : ι → A) (hs : s.Nonempty) :
    Wick φ X s = ∑ j ∈ s.erase (s.min' hs),
      φ (X (s.min' hs) * X j) * Wick φ X ((s.erase (s.min' hs)).erase j) := by
  rw [Wick,Finset.strongInduction_eq,dite_eq_left hs]

theorem Wick_congr (φ : A → ℂ) (h : ∀ i ∈ s, X i = Y i) : Wick φ X s = Wick φ Y s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hs
    · simp [he]
    have ha := min'_mem s hs
    rw [Wick_step φ X hs,Wick_step φ Y hs]
    refine sum_congr rfl fun j hj => ?_
    have ht := Finset.ssubset_of_subset_of_ssubset (erase_subset j _) (erase_ssubset ha)
    rw [h _ ha,h _ (mem_erase.mp hj).2,ih _ ht (fun i hi => h i (ht.1 hi))]

namespace RingWick

/-- `true` tracks the remainder and `false` tracks the full moment. -/
def residual (φ : A → ℂ) (X : ι → A) (s : Finset ι) (b : Bool) :=
  φ (word X s) - if b then Wick φ X s else 0

def keep (b : Bool) (m : ℕ) : Bool := if m = 1 then b else false

theorem residual_congr (φ : A → ℂ) (b : Bool) (h : ∀ i ∈ s, X i = Y i) :
    residual φ X s b = residual φ Y s b := by
  rw [residual,residual,word_congr h,Wick_congr φ h]

theorem word_min (X : ι → A) (hs : s.Nonempty) :
    word X s = X (s.min' hs) * word X (s.erase (s.min' hs)) := by
  have he : s.sort (· ≤ ·) = s.min' hs :: (s.erase (s.min' hs)).sort (· ≤ ·) := by
    have h := sort_insert (· ≤ ·) (s := s.erase (s.min' hs)) (a := s.min' hs)
      (fun i hi => min'_le _ _ (mem_erase.mp hi).2) (notMem_erase _ _)
    rwa [insert_erase (min'_mem s hs)] at h
  rw [word,word,he,List.map_cons,List.prod_cons]

theorem Wick_blocks (hs : s.Nonempty) (hc : φ (X (s.min' hs)) = 0) :
    let a := s.min' hs
    let U := s.erase a
    Wick φ X s = ∑ t ∈ U.powerset,
      if t.card = 1 then ordered φ (X a) X t * Wick φ X (U \ t) else 0 := by
  dsimp only
  rw [Wick_step φ X hs,← sum_filter,← powersetCard_eq_filter,powersetCard_one,sum_map]
  refine sum_congr rfl fun j _ => ?_
  change _ = ordered φ (X (s.min' hs)) X {j} * Wick φ X (s.erase (s.min' hs) \ {j})
  rw [ordered_one hc,sdiff_singleton_eq_erase]

theorem residual_step (hφ : φ 1 = 1) (hs : s.Nonempty) (hc : φ (X (s.min' hs)) = 0)
    (b : Bool) :
    let a := s.min' hs
    let U := s.erase a
    residual φ X s b = ∑ t ∈ U.powerset,
      ordered φ (X a) X t * residual φ X (U \ t) (keep b t.card) := by
  let a := s.min' hs
  let U := s.erase a
  have hm : φ (word X s) =
      ∑ t ∈ U.powerset, ordered φ (X a) X t * φ (word X (U \ t)) := by
    rw [word_min X hs]
    exact (reconstruct (m := fun t => φ (word X t)) (by rw [word_empty,hφ])
      (fun t => φ (X a * word X t)) U).symm
  have hw := Wick_blocks hs hc
  dsimp only at hw ⊢
  cases b
  · simp [residual,keep,hm,U,a]
  · rw [residual,ite_eq_left rfl,hm,hw,← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : t.card = 1 <;> simp [ht,residual,keep,mul_sub,U,a]

end RingWick
end Hubbard.Line
