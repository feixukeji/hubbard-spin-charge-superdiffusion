module

public import Hubbard.LineManyScale
public import Hubbard.LineManySpin
public import Hubbard.LineManyCard

/-!
# Uniform estimate for ordinary spin words with at most one current

The coefficient array can be supported on any subset of the ordered
configurations. Fixing one of the coordinates at zero implements the
quotient by simultaneous translation.
-/

@[expose] public section
noncomputable section
open Filter Real
namespace Hubbard.Line.Many

variable {l : ℕ} {β : Type*} {s : Finset β} {x : β → Fin l → ℤ}
  {C c : ℝ}

theorem ordinary_inj (hx : Set.InjOn x s) {j : Fin l} (ha : ∀ b ∈ s, x b j = 0) :
    Set.InjOn (fun q : β × ℤ => fun i => x q.1 i + q.2) (↑s ×ˢ Set.univ) := by
  rintro ⟨b,z⟩ ⟨hb,_⟩ ⟨d,y⟩ ⟨hd,_⟩ h
  have he : z = y := by simpa only [ha b hb,ha d hd,zero_add] using congrFun h j
  subst y
  exact Prod.ext (hx hb hd (funext fun i => add_right_cancel (congrFun h i))) rfl

theorem ordinary_card {D : ℕ} (hx : Set.InjOn x s)
    (hb : ∀ b ∈ s, ∀ i, (x b i).natAbs ≤ D) :
    s.card ≤ (2*D+1)^(3*l) := by
  refine many_card (m := fun _ : Fin l => 1) (x := fun b i _ => x b i)
    (fun _ => by decide) ?_ (fun b h i _ => hb b h i)
  intro b h d h' he
  exact hx h h' (funext fun i => congrFun (congrFun he i) 0)

theorem ordinary (p : Model) (hf : p.h = 0) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, ∀ {l : ℕ} {β : Type*} {s : Finset β}
      {x : β → Fin l → ℤ} {j : Fin l},
      (l:ℝ) ≤ C * Real.log R → Set.InjOn x s → (∀ b ∈ s, x b j = 0) →
      (∀ b ∈ s, ∀ i, ((x b i).natAbs:ℝ) ≤ C * R) →
      (∀ b ∈ s, ∀ i j, i < j → (x b i:ℝ) + c*(R:ℝ)^(1/4:ℝ) ≤ x b j) →
      ∀ (a : Fin l → Axis) (q : Option (Fin l)) (f : β → ℂ) (k : ℝ),
        momentumNorm p k (∑ b ∈ s, f b • spinWord p a q (x b))^2 ≤
          (currentCost p + 1) * ∑ b ∈ s, ‖f b‖^2 := by
  filter_upwards [many_word_scale p (one_le_siteNorm p) (show 0 < C+1 by positivity)
    (show 0 < c/2 by positivity), ((tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc |>.eventually_ge_atTop 8,
    eventually_ge_atTop 1]
      with R h h₃ hR
  intro l β s x j hl hx ha hb hd a q f k
  have hr : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h₀ : 0 < l := (Nat.zero_le j.val).trans_lt j.isLt
  have h₁ : (l:ℝ) ≤ (C+1)*Real.log R := hl.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hr))
  have h₂ : ∀ b ∈ s, ∀ i, (x b i).natAbs + 1 ≤ ⌊(C+1)*R⌋₊ := by
    intro b hbs i
    apply Nat.le_floor
    push_cast
    linarith [hb b hbs i]
  change 8 ≤ c*(R:ℝ)^(1/4:ℝ) at h₃
  refine le_trans (h (X := fun b => siteBlock p hf a q (x b))
    (α := fun _ => ℤ) (F := site p a q) (u := siteCost p q) h₀ h₁
    (ordinary_card hx fun b h i => (Nat.le_succ _).trans (h₂ b h i)) ?_ h₂
    (ordinary_inj hx ha) (fun b _ z i => translate_site p a q i (x b i) z)
    (site_sum p hf a q) f k) ?_
  · intro b hbs i j hij
    change (x b i:ℝ) + 4*↑(1:ℕ) + c/2*(R:ℝ)^(1/4:ℝ) ≤ (x b j:ℝ)
    push_cast
    linarith [hd b hbs i j hij]
  · exact mul_le_mul_of_nonneg_right (add_le_add (prod_siteCost p q) le_rfl) (by positivity)

end Hubbard.Line.Many