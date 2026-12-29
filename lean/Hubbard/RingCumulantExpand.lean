module

public import Hubbard.RingCumulantSum

/-!
# Absolute summation with one fixed centre

Summing each position separately avoids any assumption of permutation
symmetry of the matrices. Each position costs the same scalar sum.
-/

@[expose] public section
noncomputable section
open Finset
namespace Hubbard.Cumulant

variable {ι A J : Type*} [LinearOrder ι] [NormedRing A]
  {a : A} {φ : A → ℂ} {X : J → A} {S : Finset ι}
  {U : Finset J} {w : J → ℝ} {C : ℝ}

def replaceSum (U : Finset J) (X : J → A) (P : Finset ι) (f : ι → J) (i : ι) :=
  if i ∈ P then ∑ t ∈ U, X t else X (f i)

theorem ordered_partial_bound
    (hφ : ∀ g : J → A, φ (∑ t ∈ U, g t) = ∑ t ∈ U, φ (g t))
    (h : ∀ f : ι → J, (∀ i, f i ∈ U) →
      ‖ordered φ a (fun i => X (f i)) S‖ ≤ C * ∏ i ∈ S, w (f i))
    {P : Finset ι} (hp : P ⊆ S) (f : ι → J) (hf : ∀ i, f i ∈ U) :
    ‖ordered φ a (replaceSum U X P f) S‖ ≤
      C * (∑ t ∈ U, w t)^P.card * ∏ i ∈ S \ P, w (f i) := by
  induction P using Finset.induction_on generalizing f with
  | empty =>
    have he : replaceSum U X ∅ f = fun i => X (f i) := by
      funext i
      simp [replaceSum]
    simpa [he] using h f hf
  | @insert i P hi ih =>
    have his := hp (mem_insert_self ..)
    have hp' : P ⊆ S := (subset_insert i _).trans hp
    let F := fun t => replaceSum U X P (Function.update f i t)
    have hsum : replaceSum U X (insert i P) f i = ∑ t ∈ U, F t i := by
      simp [replaceSum,F,hi]
    have he (t) (_ : t ∈ U) (j) (hj : j ≠ i) :
        replaceSum U X (insert i P) f j = F t j := by
      simp [F,replaceSum,hj]
    rw [ordered_expand a hφ his hsum he]
    refine (norm_sum_le ..).trans ((sum_le_sum fun t ht =>
      ih hp' (Function.update f i t) (fun j => ?_)).trans_eq ?_)
    · by_cases e : j = i <;> simp [e,ht,hf]
    have hie : i ∈ S \ P := mem_sdiff.mpr ⟨his,hi⟩
    have hd : (S \ P).erase i = S \ insert i P := by
      ext j
      simp only [mem_erase,mem_sdiff,mem_insert]
      tauto
    have hw (t : J) :
        (∏ j ∈ S \ P, w (Function.update f i t j)) =
          (∏ j ∈ S \ insert i P, w (f j)) * w t := by
      rw [← prod_erase_mul _ _ hie,Function.update_self]
      refine congrArg (· * w t) (prod_congr hd fun j hj => ?_)
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; exact (mem_sdiff.mp hj).2 (mem_insert_self ..))]
    simp_rw [hw]
    rw [← mul_sum,← mul_sum,card_insert_of_notMem hi,pow_succ]
    ring

theorem ordered_sum_bound
    (hφ : ∀ g : J → A, φ (∑ t ∈ U, g t) = ∑ t ∈ U, φ (g t)) (hu : U.Nonempty)
    (h : ∀ f : ι → J, (∀ i, f i ∈ U) →
      ‖ordered φ a (fun i => X (f i)) S‖ ≤ C * ∏ i ∈ S, w (f i)) :
    ‖ordered φ a (fun _ => ∑ t ∈ U, X t) S‖ ≤ C * (∑ t ∈ U, w t)^S.card := by
  obtain ⟨t,ht⟩ := hu
  have he := ordered_partial_bound hφ h (Subset.refl S) (fun _ => t) (fun _ => ht)
  rw [ordered_congr φ a (Y := fun _ => ∑ t ∈ U, X t)
    (fun i hi => by simp [replaceSum,hi])] at he
  simpa using he

end Hubbard.Cumulant
