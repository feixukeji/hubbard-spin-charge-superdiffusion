module

public import Hubbard.LineManyKernel
public import Hubbard.ManyShift
public import Hubbard.LineManySchur
public import Hubbard.LineManySmall

/-!
# Uniform bounds for arbitrary finite arrays of separated blocks

Each free coordinate, including the relative translation, is retained by
the injective parametrization. The error term is fully explicit before
passing to the large-scale estimate.
-/

@[expose] public section
noncomputable section
open Filter
namespace Hubbard.Line.Many

variable {p : Model} {w n l D B : ℕ} {M C c : ℝ} {β : Type*} {s : Finset β}
    {X : β → Fin l → Block p w M} {α : Fin l → Type*}
    {F : ∀ i, α i → ChainAlg} {u : Fin l → ℝ} {x : β × ℤ → ∀ i, α i}

theorem pair_rows (hx : Set.InjOn x (↑s ×ˢ Set.univ))
    (hF : ∀ b ∈ s, ∀ z i, translate z (X b i).op = F i (x (b,z) i))
    (hu : ∀ i a (t : Finset (α i)), (∑ b ∈ t, ‖state p (star (F i a) * F i b)‖) ≤ u i)
    {b : β} (hb : b ∈ s) :
    (∀ a ∈ s, Summable (pairs (X b) (X a))) ∧
      (∑ a ∈ s, ∑' z : ℤ, pairs (X b) (X a) z) ≤ ∏ i, u i := by
  let K (i : Fin l) (a : α i) := ‖state p (star (F i (x (b,0) i)) * F i a)‖
  have he (a) (ha : a ∈ s) :
      pairs (X b) (X a) = fun z => ∏ i, K i (x (a,z) i) := by
    ext z
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold K
    rw [← hF _ hb 0, translate_zero, hF _ ha]
    rfl
  obtain ⟨hs,ht⟩ := sum_prod_tsum_inj (K := K) (fun _ _ => norm_nonneg _)
    (fun i => hu i (x (b,0) i)) hx
  refine ⟨fun a ha => by rw [he a ha]; exact hs a ha, ?_⟩
  exact le_of_eq_of_le (Finset.sum_congr rfl fun a ha => by rw [he a ha]) ht

theorem many_word (hM : 1 ≤ M) (hn : 0 < n) (hl : 0 < l) (hD : 2*B+n ≤ D)
    (hspace : ∀ b ∈ s, Spaced n (X b))
    (hbox : ∀ b ∈ s, ∀ i, (X b i).c.natAbs + w ≤ B)
    (hx : Set.InjOn x (↑s ×ˢ Set.univ))
    (hF : ∀ b ∈ s, ∀ z i, translate z (X b i).op = F i (x (b,z) i))
    (hu : ∀ i a (t : Finset (α i)), (∑ b ∈ t, ‖state p (star (F i a) * F i b)‖) ≤ u i)
    (f : β → ℂ) (k : ℝ) :
    momentumNorm p k (∑ b ∈ s, f b • word (X b))^2 ≤
      ((∏ i, u i) + s.card * rowError p M l n D) * ∑ b ∈ s, ‖f b‖^2 := by
  refine schur_at p k s f (fun b => word (X b))
    (fun b hb a ha => summable_word (hbox b hb) (hbox a ha)) ?_
  intro b hb
  obtain ⟨hs,ht⟩ := pair_rows hx hF hu hb
  refine (Finset.sum_le_sum (fun a ha => momentum_word hM hn hl (hspace b hb) (hspace a ha)
    (hbox b hb) (hbox a ha) hD (hs a ha) k)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact add_le_add ht le_rfl

theorem many_word_uniform (p : Model) (hM : 1 ≤ M) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, ∀ {w n l B D : ℕ} {β : Type*} {s : Finset β}
      {X : β → Fin l → Block p w M} {α : Fin l → Type*}
      {F : ∀ i, α i → ChainAlg} {u : Fin l → ℝ} {x : β × ℤ → ∀ i, α i},
      (l:ℝ) ≤ C * Real.log R → c * (R:ℝ)^(1/4:ℝ) ≤ (n:ℝ) → (D:ℝ) ≤ C * R →
      s.card ≤ (2*D+1)^(3*l) → 0 < n → 0 < l → 2*B+n ≤ D →
      (∀ b ∈ s, Spaced n (X b)) → (∀ b ∈ s, ∀ i, (X b i).c.natAbs + w ≤ B) →
      Set.InjOn x (↑s ×ˢ Set.univ) →
      (∀ b ∈ s, ∀ z i, translate z (X b i).op = F i (x (b,z) i)) →
      (∀ i a (t : Finset (α i)), (∑ b ∈ t, ‖state p (star (F i a) * F i b)‖) ≤ u i) →
      ∀ (f : β → ℂ) (k : ℝ), momentumNorm p k (∑ b ∈ s, f b • word (X b))^2 ≤
        ((∏ i, u i) + 1) * ∑ b ∈ s, ‖f b‖^2 := by
  filter_upwards [many_small p hM hC hc] with R h
  intro w n l B D β s X α F u x hl' hn' hD' hs hn hl hD hspace hbox hx hF hu f k
  refine (many_word hM hn hl hD hspace hbox hx hF hu f k).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (by positivity))
  have hs' : (s.card:ℝ) ≤ (2*(D:ℝ)+1)^(3*l) := by exact_mod_cast hs
  refine (mul_le_mul_of_nonneg_right hs' (rowError_nonneg p M l n D)).trans ?_
  rw [rowError,← mul_assoc]
  exact h l n D hl' hn' hD'

end Hubbard.Line.Many