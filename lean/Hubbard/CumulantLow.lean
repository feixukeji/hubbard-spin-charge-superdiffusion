module

public import Hubbard.CumulantOrdered
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Third and fourth ordered cumulants

For centred factors the third cumulant is the ordered moment. At fourth
order only the three products of paired moments need to be subtracted.
These identities are purely algebraic and make no commutativity assumption.
-/

@[expose] public section
noncomputable section

open Finset
namespace Hubbard.Cumulant

variable {ι A : Type*} [LinearOrder ι] [NormedRing A] {a : A} {φ : A → ℂ}

theorem ordered_rec (φ : A → ℂ) (a : A) (X : ι → A) (S : Finset ι) :
    ordered φ a X S = φ (a * word X S) -
      ∑ T ∈ S.ssubsets, ordered φ a X T * φ (word X (S \ T)) :=
  connected_eq ..

@[simp] theorem ordered_empty (φ : A → ℂ) (a : A) (X : ι → A) :
    ordered φ a X ∅ = φ a := by
  rw [ordered_rec]
  simp [ssubsets]

@[simp] theorem word_singleton (X : ι → A) (i : ι) : word X {i} = X i := by simp [word]

theorem ordered_one (ha : φ a = 0) (X : ι → A) (i : ι) :
    ordered φ a X {i} = φ (a * X i) := by
  rw [ordered_rec]
  have he : ({i} : Finset ι).ssubsets = {∅} := by
    ext S
    rw [mem_ssubsets, mem_singleton]
    exact ssubset_singleton_iff
  simp [he,ha]

theorem ordered_three (ha : φ a = 0) {X : Fin 2 → A} (hx : ∀ i, φ (X i) = 0) :
    ordered φ a X univ = φ (a * (X 0 * X 1)) := by
  have h₁ : (univ : Finset (Fin 2)).ssubsets = {∅,{0},{1}} := by decide
  have h₂ : (univ : Finset (Fin 2)).sort (· ≤ ·) = [0,1] := by rw [Fin.sort_univ]; rfl
  have h₃ : (univ : Finset (Fin 2)) \ {0} = {1} := by decide
  have h₄ : (univ : Finset (Fin 2)) \ {1} = {0} := by decide
  rw [ordered_rec, h₁]
  simp [ha,h₃,h₄,hx]
  simp only [word,h₂,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]

theorem ordered_four (ha : φ a = 0) {X : Fin 3 → A} (hx : ∀ i, φ (X i) = 0) :
    ordered φ a X univ =
      φ (a * (X 0 * (X 1 * X 2))) -
        (φ (a * X 0) * φ (X 1 * X 2) + φ (a * X 1) * φ (X 0 * X 2) +
          φ (a * X 2) * φ (X 0 * X 1)) := by
  have h₁ : (univ : Finset (Fin 3)).ssubsets =
      {∅,{0},{1},{2},{0,1},{0,2},{1,2}} := by decide
  have h₂ : (univ : Finset (Fin 3)).sort (· ≤ ·) = [0,1,2] := by rw [Fin.sort_univ]; rfl
  have e₀ : (univ : Finset (Fin 3)) \ {0} = {1,2} := by decide
  have e₁ : (univ : Finset (Fin 3)) \ {1} = {0,2} := by decide
  have e₂ : (univ : Finset (Fin 3)) \ {2} = {0,1} := by decide
  have e₃ : (univ : Finset (Fin 3)) \ {0,1} = {2} := by decide
  have e₄ : (univ : Finset (Fin 3)) \ {0,2} = {1} := by decide
  have e₅ : (univ : Finset (Fin 3)) \ {1,2} = {0} := by decide
  have h₃ : ({1,2} : Finset (Fin 3)).sort (· ≤ ·) = [1,2] := by
    rw [Finset.sort_insert _ (by decide) (by decide), Finset.sort_singleton]
  have h₄ : ({0,2} : Finset (Fin 3)).sort (· ≤ ·) = [0,2] := by
    rw [Finset.sort_insert _ (by decide) (by decide), Finset.sort_singleton]
  have h₅ : ({0,1} : Finset (Fin 3)).sort (· ≤ ·) = [0,1] := by
    rw [Finset.sort_insert _ (by decide) (by decide), Finset.sort_singleton]
  rw [ordered_rec, h₁]
  simp (disch := decide) only [Finset.sum_insert,Finset.sum_singleton]
  simp [ha,ordered_one ha,hx,e₀,e₁,e₂,e₃,e₄,e₅]
  simp only [word,h₂,h₃,h₄,h₅,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
  ring

end Hubbard.Cumulant