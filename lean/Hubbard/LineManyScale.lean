module

public import Hubbard.LineManyWord

/-!
# Uniform spacing and a fixed power scale for the many-point estimate
-/

@[expose] public section
noncomputable section
open Filter Real
namespace Hubbard.Line.Many

variable {M C c : ℝ}

theorem scale_choice (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, ∃ n : ℕ,
      0 < n ∧ (c/8)*(R:ℝ)^(1/4:ℝ) ≤ (n:ℝ) ∧
      4 + 2*(n:ℝ) ≤ c*(R:ℝ)^(1/4:ℝ) ∧
      ((2*⌊C*R⌋₊ + n : ℕ) : ℝ) ≤ (2*C+c)*R := by
  have ht := ((tendsto_rpow_atTop (show (0:ℝ)<1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop 8] with R hR hs
  change 8 ≤ c * (R:ℝ)^(1/4:ℝ) at hs
  have hr : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hr' : (R:ℝ)^(1/4:ℝ) ≤ R := by
    simpa using Real.rpow_le_rpow_of_exponent_le hr (show (1/4:ℝ) ≤ 1 by norm_num)
  let n := ⌊c * (R:ℝ)^(1/4:ℝ)/4⌋₊
  have hlo : c * (R:ℝ)^(1/4:ℝ)/4 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hhi : (n:ℝ) ≤ c * (R:ℝ)^(1/4:ℝ)/4 := Nat.floor_le (by positivity)
  refine ⟨n, Nat.cast_pos (α := ℝ) |>.mp (by linarith), by linarith, by linarith, ?_⟩
  push_cast
  linarith [Nat.floor_le (show 0 ≤ C*(R:ℝ) by positivity),
    mul_le_mul_of_nonneg_left hr' hc.le]

theorem many_word_scale (p : Model) (hM : 1 ≤ M) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, ∀ {w l : ℕ} {β : Type*} {s : Finset β}
      {X : β → Fin l → Block p w M} {α : Fin l → Type*}
      {F : ∀ i, α i → ChainAlg} {u : Fin l → ℝ} {x : β × ℤ → ∀ i, α i},
      0 < l → (l:ℝ) ≤ C * Real.log R → s.card ≤ (2*⌊C*R⌋₊+1)^(3*l) →
      (∀ b ∈ s, ∀ i j, i < j → ((X b i).c:ℝ) + 4*w + c*(R:ℝ)^(1/4:ℝ) ≤ (X b j).c) →
      (∀ b ∈ s, ∀ i, (X b i).c.natAbs + w ≤ ⌊C*R⌋₊) →
      Set.InjOn x (↑s ×ˢ Set.univ) →
      (∀ b ∈ s, ∀ z i, translate z (X b i).op = F i (x (b,z) i)) →
      (∀ i a (t : Finset (α i)), (∑ b ∈ t, ‖state p (star (F i a) * F i b)‖) ≤ u i) →
      ∀ (f : β → ℂ) (k : ℝ), momentumNorm p k (∑ b ∈ s, f b • word (X b))^2 ≤
        ((∏ i, u i) + 1) * ∑ b ∈ s, ‖f b‖^2 := by
  filter_upwards [many_word_uniform p hM (show 0 < 2*C+c by positivity)
    (show 0 < c/8 by positivity), scale_choice hC hc, eventually_ge_atTop 1]
      with R h ⟨n,hn,hlo,hhi,hD⟩ hR
  intro w l β s X α F u x hl hl' hs hspace hbox hx hF hu f k
  have h₁ : (l:ℝ) ≤ (2*C+c)*Real.log R := hl'.trans
    (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by exact_mod_cast hR)))
  have hs' : s.card ≤ (2*(2*⌊C*R⌋₊+n)+1)^(3*l) :=
    hs.trans (Nat.pow_le_pow_left (by omega) _)
  refine h h₁ hlo hD hs' hn hl le_rfl ?_ hbox hx hF hu f k
  intro b hb i j hij
  have h' := hspace b hb i j hij
  exact_mod_cast (show ((X b i).c:ℝ) + 4*w + 2*n ≤ (X b j).c by linarith)

end Hubbard.Line.Many