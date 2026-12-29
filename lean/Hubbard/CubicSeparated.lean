module

public import Hubbard.CubicSlice
public import Hubbard.CubicAverageSupport
public import Hubbard.CubicBarycenter

/-!
# Ordered support and finite differences at old coordinates

The integer g counts spin positions to the left of the distinguished
current. Spacing conditions are closed subsets of the real configuration
space, so they persist under arbitrary strings of coordinate derivatives.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m g : ℕ} {d ℓ D : ℝ} {f : Profile m}

def Separated (g : ℕ) (d : ℝ) (f : Profile m) : Prop :=
  ∀ x, f x ≠ 0 →
    (∀ i j : Fin m, i < j → x (some i) + d ≤ x (some j)) ∧
    ∀ i : Fin m, if i.val < g then x (some i) + d ≤ x none else x none + d ≤ x (some i)

theorem Separated.jet (hf : Separated g d f) (w : List (Option (Fin m))) :
    Separated g d (Cubic.jet w f) := by
  intro x hx
  have h (i j : Option (Fin m)) (he : ∀ y, f y ≠ 0 → y i + d ≤ y j) : x i + d ≤ x j :=
    jet_closed_support (isClosed_le ((continuous_apply i).add continuous_const)
      (continuous_apply j)) he hx
  constructor
  · exact fun i j hij => h _ _ (fun y hy => (hf y hy).1 i j hij)
  · intro i
    split <;> rename_i hi <;> apply h <;> intro y hy <;> simpa [hi]
      using (hf y hy).2 i

theorem Separated.partialAt (hf : Separated g d f) (i : Option (Fin m)) :
    Separated g d (Cubic.partialAt i f) := hf.jet [i]

theorem SpanBound.jet {ι : Type} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (hf : SpanBound D F) (w : List ι) : SpanBound D (Cubic.jet w F) := by
  intro x hx i j
  exact jet_closed_support (isClosed_le ((continuous_apply i).sub (continuous_apply j)).abs
    continuous_const) (fun y hy => hf y hy i j) hx

theorem SpanBound.partialAt {ι : Type} [DecidableEq ι] {F : (ι → ℝ) → ℝ}
    (hf : SpanBound D F) (i : ι) : SpanBound D (Cubic.partialAt i F) := hf.jet [i]

theorem SpanBound.rename {ι κ : Type} {F : (ι → ℝ) → ℝ}
    (hf : SpanBound D F) (e : ι ≃ κ) : SpanBound D (Cubic.rename e F) := by
  intro x hx i j
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  exact hf (x ∘ e) hx i j

theorem Separated.nearby (hf : Separated g d f) (hℓ : 0 ≤ ℓ)
    {y : OldSites m} {z : ℝ}
    (hy : slice f y z ≠ 0 ∨ ∃ i, slice (oldStep i f) y z ≠ 0)
    {j : ℕ} (u : Fin j → ℤ) (hu : ∀ i, |(u i:ℝ)-z| ≤ 2*ℓ+2) :
    (∀ i j : Fin m, i < j → (y i:ℝ) + (d-2*ℓ-3) ≤ y j) ∧
    ∀ (i : Fin m) (k : Fin j),
      if i.val < g then (y i:ℝ) + (d-2*ℓ-3) ≤ u k else (u k:ℝ) + (d-2*ℓ-3) ≤ y i := by
  obtain ⟨v,hv,hb⟩ : ∃ v : OldSites m, slice f v z ≠ 0 ∧
      ∀ i, (y i:ℝ) ≤ v i ∧ (v i:ℝ) ≤ y i + (1:ℝ) := by
    by_cases he : slice f y z = 0
    · obtain ⟨i,hi⟩ := hy.resolve_left (not_not.mpr he)
      rw [slice_step,he,sub_zero] at hi
      refine ⟨move y i 1,hi,?_⟩
      intro k
      rw [move]
      split <;> push_cast <;> constructor <;> linarith
    · exact ⟨y,he,fun _ => ⟨le_rfl,by linarith⟩⟩
  have h := hf (row v z) (fun he => hv (by simp [slice,he]))
  constructor
  · intro i k hik
    have h₁ : (v i:ℝ) + d ≤ v k := h.1 i k hik
    linarith [(hb i).1,(hb k).2]
  · intro i k
    have h₁ : if i.val < g then (v i:ℝ) + d ≤ z else z + d ≤ v i := h.2 i
    have h₂ := abs_le.mp (hu k)
    split <;> rename_i hi
    · rw [ite_eq_left hi] at h₁
      linarith [(hb i).1]
    · rw [ite_eq_right hi] at h₁
      linarith [(hb i).2]

end Hubbard.Line.Cubic
