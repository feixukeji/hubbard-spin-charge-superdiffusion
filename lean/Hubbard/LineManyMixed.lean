module

public import Hubbard.LineManyMixedSpace
public import Hubbard.LineManyScale

/-!
# The many-point estimate with a consecutive colon product

The uniform constant depends on the model, the fixed range and the
operator norm bound of the exceptional sites. The number of ordinary
spins, the choice of axes, the marked current and the internal offsets
do not occur in this constant.
-/

@[expose] public section
noncomputable section
open Filter Real
namespace Hubbard.Line.Many

variable {p : Model} {w m j g n D L : ℕ} {M C c : ℝ} {β : Type*} {s : Finset β}
  {x : β → Fin j ⊕ Fin m → ℤ} {pivot : Fin j ⊕ Fin m}

def mixedCost (p : Model) (w : ℕ) (M : ℝ) := groupCost p w M * currentCost p + 1

theorem mixedCost_pos (p : Model) (w : ℕ) (M : ℝ) : 0 < mixedCost p w M :=
  add_pos_of_nonneg_of_pos (mul_nonneg (groupCost_nonneg ..)
    (zero_le_one.trans (one_le_currentCost p))) zero_lt_one

theorem mixed_card (hj : j ≤ 3) (hx : Set.InjOn x s)
    (hb : ∀ b ∈ s, ∀ i, (x b i).natAbs ≤ D) :
    s.card ≤ (2*D+1)^(3*(m+1)) := by
  let t := Fintype.piFinset (fun _ : Fin j ⊕ Fin m => box D)
  have h : Set.MapsTo x s t := by
    intro b hbs
    exact Fintype.mem_piFinset.mpr fun i => mem_box.mpr (by have := hb b hbs i; omega)
  refine (Finset.card_le_card_of_injOn x h hx).trans ?_
  have he : (box D).card = 2*D+1 := by rw [box,Int.card_Icc]; omega
  unfold t
  rw [Fintype.card_piFinset,Finset.prod_const,he,Finset.card_univ,Fintype.card_sum,
    Fintype.card_fin,Fintype.card_fin]
  exact pow_le_pow_right₀ (by omega) (by omega)

theorem mixed_bound (hf : p.h = 0) (hM : 1 ≤ M) (a : Fin m → Axis) (q : Option (Fin m))
    (S : Fin j → Block p w M) (hS : ∀ i, (S i).c = 0) (hj : 1 ≤ j) (hj' : j ≤ 3)
    (hx : Set.InjOn x s) (ha : ∀ b ∈ s, x b pivot = 0)
    (hb : ∀ b ∈ s, ∀ i, (x b i).natAbs + (w+1) ≤ L)
    (hg : g ≤ m) (hn : 0 < n) (hd : ∀ b ∈ s, Geometry w n g (x b))
    (hD : 2*L+n ≤ D)
    (hs : (2*(D:ℝ)+1)^(3*(m+1)) * rowError p (mixedNorm p M) (m+1) n D ≤ 1)
    (f : β → ℂ) (k : ℝ) :
    momentumNorm p k (∑ b ∈ s, f b •
      (groupAt S (x b ∘ Sum.inl) * spinWord p a q (x b ∘ Sum.inr)))^2 ≤
      mixedCost p w M * ∑ b ∈ s, ‖f b‖^2 := by
  let e := splitOrder g hg
  let X := fun b => orderedSites p hf M a q e (x b)
  let A := fun b => groupAt S (x b ∘ Sum.inl)
  have he : (∑ b ∈ s, f b • (groupAt S (x b ∘ Sum.inl) * spinWord p a q (x b ∘ Sum.inr))) =
      ∑ b ∈ s, f b • (word (X b) * A b) :=
    Finset.sum_congr rfl fun b hbs =>
      congrArg (f b • ·) (mixed_reorder S a q hf hM hj' hS hg hn (hd b hbs))
  rw [he]
  refine (many_outer (X := X) (A := A) (one_le_mixedNorm p M) hn hD
    (fun b hbs => mixed_outer S a q hf hM hj' hS hg (hd b hbs))
    (fun b hbs => mixed_box S a q hf hS e (hb b hbs))
    (fun b _ => mixed_rows S a q e hf hM hj hj' hS hx ha b) f k).trans ?_
  have hcard : (s.card:ℝ) ≤ (2*(D:ℝ)+1)^(3*(m+1)) := by
    exact_mod_cast mixed_card (D := D) hj' hx (fun b hbs i => by have := hb b hbs i; omega)
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_right hcard (rowError_nonneg ..)).trans hs)) (by positivity)

theorem mixed (p : Model) (hf : p.h = 0) {M C c : ℝ} {w : ℕ}
    (hM : 1 ≤ M) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, ∀ {m j : ℕ} {β : Type*} {s : Finset β}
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
  let T := C + (w+1:ℝ)
  have hT : 0 < T := by unfold T; positivity
  have ht := ((tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop (show 0 < c/2 by positivity)
  filter_upwards [many_small p (one_le_mixedNorm p M) (show 0 < 2*T+c/2 by positivity)
    (show 0 < c/2/8 by positivity), scale_choice hT (show 0 < c/2 by positivity),
    ht.eventually_ge_atTop w, eventually_ge_atTop 1] with R hs ⟨n,hn,hlo,hhi,hD⟩ hw hR
  intro m j β s x pivot a q S hS hj hj' hl hx ha hb ho g hg hd f k
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  let L := ⌊T*R⌋₊
  let D := 2*L+n
  have h₁ : ((m+1:ℕ):ℝ) ≤ (2*T+c/2)*Real.log R := by
    rw [Nat.cast_succ]
    refine hl.trans (mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hr))
    unfold T
    linarith [Nat.cast_nonneg (α := ℝ) w]
  change (w:ℝ) ≤ c/2*(R:ℝ)^(1/4:ℝ) at hw
  have h₂ : 4+(w:ℝ)+2*n ≤ c*(R:ℝ)^(1/4:ℝ) := by linarith
  refine mixed_bound (L := L) (D := D) hf hM a q S hS hj hj' hx ha ?_ hg hn ?_ le_rfl ?_ f k
  · intro b hbs i
    apply Nat.le_floor
    push_cast
    unfold T
    linarith [hb b hbs i,mul_le_mul_of_nonneg_left hr (show 0 ≤ (w:ℝ)+1 by positivity)]
  · intro b hbs
    constructor
    · intro i k h
      exact_mod_cast (show (x b (.inr i):ℝ)+4+2*n ≤ x b (.inr k) by
        linarith [ho b hbs i k h,Nat.cast_nonneg (α := ℝ) w])
    · intro i k
      have hu := hd b hbs i k
      by_cases hi : i.val < g
      · rw [ite_eq_left hi] at hu ⊢
        exact_mod_cast (show (x b (.inr i):ℝ)+4+w+2*n ≤ x b (.inl k) by linarith)
      · rw [ite_eq_right hi] at hu ⊢
        exact_mod_cast (show (x b (.inl k):ℝ)+4+w+2*n ≤ x b (.inr i) by linarith)
  · rw [rowError, ← mul_assoc]
    exact hs (m+1) n D h₁ hlo hD

end Hubbard.Line.Many