module

public import Hubbard.LineManyMixed
public import Hubbard.LineManyOrdinary

/-!
# Many-point bounds at real scales

Rounding the scale down preserves the spacing condition. The two upper
bounds use the doubled geometric constant after the rounding. This change
does not affect the constants in the estimates.
-/

@[expose] public section
noncomputable section
open Filter Real
namespace Hubbard.Line.Many

theorem floor_scale {R C c : ℝ} (hr : 3 ≤ R) (hC : 0 < C) (hc : 0 < c) :
    C * Real.log R ≤ (2*C) * Real.log ⌊R⌋₊ ∧ C * R ≤ (2*C) * ⌊R⌋₊ ∧
      c * (⌊R⌋₊:ℝ)^(1/4:ℝ) ≤ c * R^(1/4:ℝ) := by
  have h := Nat.lt_floor_add_one R
  have hu : 2 ≤ (⌊R⌋₊:ℝ) := by linarith
  have hr' : R ≤ (⌊R⌋₊:ℝ)^2 := by nlinarith
  have hl := Real.log_le_log (show 0 < R by linarith) hr'
  rw [Real.log_pow] at hl
  push_cast at hl
  exact ⟨(mul_le_mul_of_nonneg_left hl hC.le).trans_eq (by ring),
    (mul_le_mul_of_nonneg_left (show R ≤ 2*(⌊R⌋₊:ℝ) by linarith) hC.le).trans_eq
      (by ring), mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (Nat.floor_le (by linarith)) (by norm_num)) hc.le⟩

theorem ordinary_real {C c : ℝ} (p : Model) (hf : p.h = 0) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, ∀ {l : ℕ} {β : Type*} {s : Finset β}
      {x : β → Fin l → ℤ} {j : Fin l},
      (l:ℝ) ≤ C * Real.log R → Set.InjOn x s → (∀ b ∈ s, x b j = 0) →
      (∀ b ∈ s, ∀ i, ((x b i).natAbs:ℝ) ≤ C * R) →
      (∀ b ∈ s, ∀ i j, i < j → (x b i:ℝ) + c*(R:ℝ)^(1/4:ℝ) ≤ x b j) →
      ∀ (a : Fin l → Axis) (q : Option (Fin l)) (f : β → ℂ) (k : ℝ),
        momentumNorm p k (∑ b ∈ s, f b • spinWord p a q (x b))^2 ≤
          (currentCost p + 1) * ∑ b ∈ s, ‖f b‖^2 := by
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually
    (ordinary p hf (show 0 < 2*C by positivity) hc),eventually_ge_atTop 3] with R h hr
  obtain ⟨hl,hb,hd⟩ := floor_scale hr hC hc
  intro l β s x j hm hx ha hu hv
  exact h (hm.trans hl) hx ha (fun b hbs i => (hu b hbs i).trans hb)
    (fun b hbs i j hij => (add_le_add_right hd _).trans (hv b hbs i j hij))

theorem mixed_real (p : Model) (hf : p.h = 0) {M C c : ℝ} {w : ℕ}
    (hM : 1 ≤ M) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ R : ℝ in atTop, ∀ {m j : ℕ} {β : Type*} {s : Finset β}
      {x : β → Fin j ⊕ Fin m → ℤ} {pivot : Fin j ⊕ Fin m}
      (a : Fin m → Axis) (q : Option (Fin m)) (S : Fin j → Block p w M),
      (∀ i, (S i).c = 0) → 1 ≤ j → j ≤ 3 → (m:ℝ)+1 ≤ C*Real.log R →
      Set.InjOn x s → (∀ b ∈ s, x b pivot = 0) →
      (∀ b ∈ s, ∀ i, ((x b i).natAbs:ℝ) ≤ C*R) →
      (∀ b ∈ s, ∀ i k, i < k → (x b (.inr i):ℝ) + c*(R:ℝ)^(1/4:ℝ) ≤ x b (.inr k)) →
      ∀ g : ℕ, g ≤ m →
      (∀ b ∈ s, ∀ i k, if i.val < g then
        (x b (.inr i):ℝ)+c*(R:ℝ)^(1/4:ℝ) ≤ x b (.inl k)
        else (x b (.inl k):ℝ)+c*(R:ℝ)^(1/4:ℝ) ≤ x b (.inr i)) →
      ∀ (f : β → ℂ) (k : ℝ),
        momentumNorm p k (∑ b ∈ s, f b •
          (groupAt S (x b ∘ Sum.inl) * spinWord p a q (x b ∘ Sum.inr)))^2 ≤
          mixedCost p w M * ∑ b ∈ s, ‖f b‖^2 := by
  filter_upwards [(tendsto_nat_floor_atTop (α := ℝ)).eventually
    (mixed p hf (w := w) hM (show 0 < 2*C by positivity) hc),eventually_ge_atTop 3] with R h hr
  obtain ⟨hl,hb,hd⟩ := floor_scale hr hC hc
  intro m j β s x pivot a q S hS hj hj' hm hx ha hu hv g hg hw
  refine h a q S hS hj hj' (hm.trans hl) hx ha (fun b hbs i => (hu b hbs i).trans hb)
    (fun b hbs i k hik => (add_le_add_right hd _).trans (hv b hbs i k hik)) g hg ?_
  intro b hbs i k
  have he := hw b hbs i k
  split <;> rename_i hi
  · rw [ite_eq_left hi] at he
    exact (add_le_add_right hd _).trans he
  · rw [ite_eq_right hi] at he
    exact (add_le_add_right hd _).trans he

end Hubbard.Line.Many
