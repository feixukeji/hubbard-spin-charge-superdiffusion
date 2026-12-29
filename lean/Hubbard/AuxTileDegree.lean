module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Abel

/-!
# Degree in the retained bond indicators

On finite sets of bond labels a function has degree at most `d` if it is
a sum of terms depending on at most `d` labels each. This formulation
works for operator-valued coefficients, including ordered products.
-/

@[expose] public section
namespace Hubbard.AuxTile

def DependsOn {V : Type*} (s : Finset ℕ) (f : Finset ℕ → V) : Prop :=
  ∀ B C, (∀ x ∈ s, x ∈ B ↔ x ∈ C) → f B = f C

inductive DegreeLE {V : Type*} [Add V] (d : ℕ) : (Finset ℕ → V) → Prop where
  | term {s : Finset ℕ} {f : Finset ℕ → V} (hs : s.card ≤ d) (hf : DependsOn s f) :
      DegreeLE d f
  | add {f g : Finset ℕ → V} (hf : DegreeLE d f) (hg : DegreeLE d g) :
      DegreeLE d (fun B => f B + g B)

namespace DegreeLE
variable {V W R : Type*} {d n : ℕ}

section
variable [Add V] [Add W] [Add R] {f : Finset ℕ → V} {g : Finset ℕ → W}

theorem const (v : V) : DegreeLE d (fun _ => v) :=
  term (s := ∅) (by simp) fun _ _ _ => rfl

theorem mono (hf : DegreeLE d f) (h : d ≤ n) : DegreeLE n f := by
  induction hf with
  | term hs hf => exact term (hs.trans h) hf
  | add _ _ ih₁ ih₂ => exact add ih₁ ih₂

theorem map (hf : DegreeLE d f) (F : V → W) (ha : ∀ x y, F (x + y) = F x + F y) :
    DegreeLE d (fun B => F (f B)) := by
  induction hf with
  | term hs hf => exact term hs fun B C h => congrArg F (hf B C h)
  | add _ _ ih₁ ih₂ => simp_rw [ha]; exact add ih₁ ih₂

theorem bilinear (F : V → W → R)
    (hl : ∀ x y z, F (x + y) z = F x z + F y z)
    (hr : ∀ x y z, F x (y + z) = F x y + F x z)
    (hf : DegreeLE d f) (hg : DegreeLE n g) : DegreeLE (d + n) (fun B => F (f B) (g B)) := by
  induction hf with
  | @term s f hs hf =>
    induction hg with
    | @term t g ht hg =>
      refine term ((Finset.card_union_le s t).trans (Nat.add_le_add hs ht)) ?_
      intro B C h
      exact congrArg₂ F (hf B C (fun x hx => h x (Finset.mem_union_left _ hx)))
        (hg B C (fun x hx => h x (Finset.mem_union_right _ hx)))
    | add _ _ ih₁ ih₂ => simp_rw [hr]; exact add ih₁ ih₂
  | add _ _ ih₁ ih₂ => simp_rw [hl]; exact add ih₁ ih₂

end

theorem sum [AddCommMonoid V] {ι : Type*} {s : Finset ι} {F : ι → Finset ℕ → V}
    (h : ∀ i ∈ s, DegreeLE d (F i)) : DegreeLE d (fun B => ∑ i ∈ s, F i B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self ..)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

section
variable [AddCommGroup V] {f g : Finset ℕ → V}

theorem sub (hf : DegreeLE d f) (hg : DegreeLE d g) : DegreeLE d (fun B => f B - g B) := by
  simp_rw [sub_eq_add_neg]
  exact add hf (hg.map Neg.neg neg_add)

private lemma constant (hf : DegreeLE 0 f) (B C : Finset ℕ) : f B = f C := by
  induction hf with
  | @term s f hs hf =>
    have : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    exact hf B C (by simp [this])
  | add _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂

/-- Turning one bond on and off lowers the degree of the difference by one. -/
theorem difference (hf : DegreeLE (d + 1) f) (e : ℕ) :
    DegreeLE d (fun B => f (insert e B) - f (B.erase e)) := by
  induction hf with
  | @term s f hs hf =>
    by_cases he : e ∈ s
    · refine term (s := s.erase e) (by rw [Finset.card_erase_of_mem he]; omega) ?_
      intro B C h
      refine congrArg₂ (· - ·) (hf _ _ ?_) (hf _ _ ?_)
      all_goals
        intro x hx
        by_cases hxe : x = e
        · subst x; simp
        · simp [hxe, h x (Finset.mem_erase.mpr ⟨hxe, hx⟩)]
    · have h (B : Finset ℕ) : f (insert e B) = f (B.erase e) := by
        apply hf
        intro x hx
        have hxe : x ≠ e := fun heq => he (heq ▸ hx)
        simp [hxe]
      simp_rw [h, sub_self]
      exact const _
  | @add f g _ _ ih₁ ih₂ =>
    have h (B : Finset ℕ) :
        f (insert e B) + g (insert e B) - (f (B.erase e) + g (B.erase e)) =
          (f (insert e B) - f (B.erase e)) + (g (insert e B) - g (B.erase e)) := by abel
    simp_rw [h]
    exact add ih₁ ih₂

/-- A function requiring every label in `s` to be present is identically zero
when the number of those labels exceeds its degree. -/
theorem zero_of_missing (hf : DegreeLE d f) {s : Finset ℕ} (hs : d < s.card)
    (hm : ∀ e ∈ s, ∀ B, e ∉ B → f B = 0) (B : Finset ℕ) : f B = 0 := by
  induction d generalizing s f with
  | zero =>
    obtain ⟨e, he⟩ := Finset.card_pos.mp hs
    exact (hf.constant B (B.erase e)).trans (hm e he _ (Finset.notMem_erase _ _))
  | succ d ih =>
    obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    by_cases hb : e ∈ B
    · have hd : d < (s.erase e).card := by rw [Finset.card_erase_of_mem he]; omega
      have hz : ∀ x ∈ s.erase e, ∀ C : Finset ℕ, x ∉ C →
          f (insert e C) - f (C.erase e) = 0 := by
        intro x hx C hC
        obtain ⟨hne, hxs⟩ := Finset.mem_erase.mp hx
        rw [hm x hxs _ (by simp [hne, hC]), hm x hxs _ (by simp [hC]), sub_zero]
      have h := ih (hf.difference e) hd hz
      simpa only [Finset.insert_eq_of_mem hb, hm e he _ (Finset.notMem_erase e B), sub_zero] using h
    · exact hm e he B hb

end
end DegreeLE
end Hubbard.AuxTile
