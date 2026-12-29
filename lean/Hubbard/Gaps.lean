/-
Portions adapted from Conseq2.lean in feixukeji/heisenberg-spin-superdiffusion.
Copyright 2026 Xulei Sun. Released under the Apache License 2.0.
Modified for the finite-temperature Hubbard estimates and Lean 4.36.
-/
module

public import Hubbard.Exceptional

/-! # Intervals without exceptional times (Proposition 4.3(a)–(c)) -/

@[expose] public section

open MeasureTheory Filter

namespace Hubbard.Products

variable {D : ℝ → ℝ}

/-- Proposition 4.3(a), in the interior of each interval. -/
theorem bad_interval (h : Products D) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ T in atTop, ∀ a b : ℝ, 0 ≤ a → b ≤ 2 * T →
      T ^ (3/4 + 5/4 * ε + 2 * δ) ≤ b - a → ∃ t, a < t ∧ t < b ∧ 0 < t ∧ t ^ ε ≤ D t := by
  obtain ⟨C, hC, hm⟩ := h.bad_measure hε
  let q := 3/4 + 5/4 * ε
  have ev := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually hm
  filter_upwards [ev, (tendsto_rpow_atTop (show 0 < 2 * δ by linarith)).eventually_gt_atTop
    (C * 2 ^ q), eventually_gt_atTop (0 : ℝ)] with T h1 h2 hT a b ha hb hab
  by_contra hcon
  push Not at hcon
  have hsub : Set.Ioo a b ⊆ Bad D ε ∩ Set.Icc 0 (2 * T) := fun t ht =>
    ⟨⟨ha.trans_lt ht.1, hcon t ht.1 ht.2 (ha.trans_lt ht.1)⟩,
      ha.trans ht.1.le, ht.2.le.trans hb⟩
  have h3 := (measure_mono hsub).trans h1
  simp only [id, Real.volume_Ioo] at h3
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  rw [Real.mul_rpow (by norm_num) hT.le, ← mul_assoc] at h4
  rw [Real.rpow_add hT, mul_comm] at hab
  exact (not_lt_of_ge (hab.trans h4)) (mul_lt_mul_of_pos_right h2 (Real.rpow_pos_of_pos hT q))

private lemma mbad (h : Products D) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, tD D T ≤ T ^ (1 + ε) → T ^ (3/2 * (1 - ε) - δ) ≤ Estar D T := by
  obtain ⟨_, _, c, hc, hh⟩ := h.bad_large ε
  filter_upwards [hh, ev_const_le (1/c) hδ, eventually_gt_atTop (0:ℝ)] with T h1 h2 hT hbad
  refine le_trans ?_ (h1 hbad).2
  rw [Real.rpow_sub hT, div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hc] at h2
  calc _ = 1 * T ^ (3/2 * (1 - ε)) := by rw [one_mul]
    _ ≤ (T ^ δ * c) * T ^ (3/2 * (1 - ε)) := by gcongr
    _ = _ := by ring

/-- Proposition 4.3(b). -/
theorem gap (h : Products D) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 20) (hδ : 0 < δ)
    (hδ1 : δ < 1 / 100) :
    ∀ᶠ S in atTop, D S < S ^ ε →
      (∀ t, S ^ (4 / 3 + 2 * ε + 2 * δ) ≤ t → t ≤ S ^ (2 - 8 * ε - 5 * δ) → t ^ ε ≤ D t) ∧
      (∀ t, S < t → D t < t ^ ε →
        t ^ (3 / 2 * (1 - ε) - δ) ≤ 4 * Estar D S ∨ S ^ (2 - 8 * ε - 5 * δ) < t) := by
  have e1 := eventually_forall_ge_atTop.2 ((h.mbad ε hδ).and (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨K, hK, hq⟩ := h.quad
  filter_upwards [e1, ev_const_le 5 (by linarith : 0 < δ / 2), ev_const_le (4 * K + 1) hδ,
    eventually_gt_atTop (1 : ℝ)] with S h1 h5 hK' hS1 hbad
  have hS : 0 < S := by linarith
  have hES : tD D S ≤ S ^ (1 + ε) := (tD_lt_of_bad ⟨hS, hbad⟩).le
  have second : ∀ t, S < t → D t < t ^ ε →
      t ^ (3 / 2 * (1 - ε) - δ) ≤ 4 * Estar D S ∨ S ^ (2 - 8 * ε - 5 * δ) < t := by
    intro t hSt hbt
    have ht : 0 < t := hS.trans hSt
    have g1 := (h1 t hSt.le).1 (tD_lt_of_bad ⟨ht, hbt⟩).le
    have g2 := h.Estar_scale hS ht.le
    by_contra hcon
    push Not at hcon
    obtain ⟨c1, c2⟩ := hcon
    -- case (B)
    have g3 : t ^ (3 / 2 * (1 - ε) - δ) < 4 * (t / S) ^ 2 * S ^ (1 + ε) := by
      have : (t / S) ^ 2 * tD D S ≤ (t / S) ^ 2 * S ^ (1 + ε) := by gcongr
      nlinarith
    have g4 : S ^ (1 - ε) < 4 * t ^ (1 / 2 + 3 / 2 * ε + δ) := by
      have hq : 0 < t ^ (3 / 2 * (1 - ε) - δ) := Real.rpow_pos_of_pos ht _
      have e2 : t ^ (3 / 2 * (1 - ε) - δ) * t ^ (1 / 2 + 3 / 2 * ε + δ) = t ^ 2 := by
        rw [← Real.rpow_add ht, ← Real.rpow_natCast]; congr 1; push_cast; ring
      have e3 : S ^ (1 - ε) * S ^ (1 + ε) = S ^ 2 := by
        rw [← Real.rpow_add hS, ← Real.rpow_natCast]; congr 1; push_cast; ring
      have hSq : 0 < S ^ (1 + ε) := Real.rpow_pos_of_pos hS _
      have g5 : t ^ (3 / 2 * (1 - ε) - δ) * S ^ (1 - ε)
          < t ^ (3 / 2 * (1 - ε) - δ) * (4 * t ^ (1 / 2 + 3 / 2 * ε + δ)) := by
        have g6 : t ^ (3 / 2 * (1 - ε) - δ) * S ^ 2 < 4 * t ^ 2 * S ^ (1 + ε) := by
          have := mul_lt_mul_of_pos_right g3 (by positivity : 0 < S ^ 2)
          calc _ < _ := this
            _ = _ := by field_simp
        have g7 : (t ^ (3 / 2 * (1 - ε) - δ) * S ^ (1 - ε)) * S ^ (1 + ε)
            < (4 * t ^ 2) * S ^ (1 + ε) := by rw [mul_assoc, e3]; exact g6
        have g8 := lt_of_mul_lt_mul_right g7 hSq.le
        calc _ < _ := g8
          _ = _ := by rw [← e2]; ring
      exact lt_of_mul_lt_mul_left g5 hq.le
    have g5 : t ^ (1 / 2 + 3 / 2 * ε + δ) ≤ S ^ (1 - ε - δ / 2) := by
      calc _ ≤ (S ^ (2 - 8 * ε - 5 * δ)) ^ (1 / 2 + 3 / 2 * ε + δ) :=
            Real.rpow_le_rpow ht.le c2 (by linarith)
        _ = S ^ ((2 - 8 * ε - 5 * δ) * (1 / 2 + 3 / 2 * ε + δ)) := by rw [← Real.rpow_mul hS.le]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hS1.le (by nlinarith [mul_pos hε hδ])
    have g6 : S ^ (1 - ε) = S ^ (1 - ε - δ / 2) * S ^ (δ / 2) := by
      rw [← Real.rpow_add hS]; congr 1; ring
    have hp : 0 < S ^ (1 - ε - δ / 2) := Real.rpow_pos_of_pos hS _
    rw [g6] at g4
    nlinarith
  refine ⟨fun t ht1 ht2 => ?_, second⟩
  by_contra hcon
  push Not at hcon
  have hSt : S < t := by
    refine lt_of_lt_of_le ?_ ht1
    calc S = S ^ (1 : ℝ) := (Real.rpow_one S).symm
      _ < _ := Real.rpow_lt_rpow_of_exponent_lt hS1 (by linarith)
  rcases second t hSt hcon with hA | hB
  · have hup : Estar D S ≤ K * S ^ 2 :=
      Motion.Estar_le hS.le fun u h0 hu => (hq u h0).trans (by gcongr)
    have g1 : S ^ (2 + δ) ≤ t ^ (3 / 2 * (1 - ε) - δ) := by
      calc S ^ (2 + δ) ≤ S ^ ((4 / 3 + 2 * ε + 2 * δ) * (3 / 2 * (1 - ε) - δ)) :=
            Real.rpow_le_rpow_of_exponent_le hS1.le (by
              nlinarith [mul_pos hε (sub_pos.mpr hδ1), mul_pos hε (sub_pos.mpr hε1),
                mul_pos hδ (sub_pos.mpr hδ1)])
        _ = (S ^ (4 / 3 + 2 * ε + 2 * δ)) ^ (3 / 2 * (1 - ε) - δ) := Real.rpow_mul hS.le _ _
        _ ≤ _ := Real.rpow_le_rpow (by positivity) ht1 (by linarith)
    rw [Real.rpow_add hS, Real.rpow_two] at g1
    have hlt : 4 * K < S ^ δ := by linarith
    linarith [mul_lt_mul_of_pos_left hlt (pow_pos hS 2)]
  · linarith

/-- Proposition 4.3(c). -/
theorem window (h : Products D) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε < 1 / 25) (hδ : 0 < δ)
    (hδ1 : δ < 1 / 100) :
    ∀ᶠ X in atTop, ∃ Y, X ≤ Y ∧ Y ≤ X ^ (2 + 3 * ε + 3 * δ) ∧
      ∀ t, Y ≤ t → t ≤ Y ^ (3 / 2 - 9 * ε - 6 * δ) → t ^ ε ≤ D t := by
  have e1 := eventually_forall_ge_atTop.2 (h.gap hε (by linarith) hδ hδ1)
  filter_upwards [e1, eventually_ge_atTop (1 : ℝ)] with X h1 hX1
  have hX : 0 < X := by linarith
  have mono : ∀ {a b : ℝ}, a ≤ b → X ^ a ≤ X ^ b := fun hab =>
    Real.rpow_le_rpow_of_exponent_le hX1 hab
  by_cases hex : ∃ S, X ≤ S ∧ S ≤ X ^ (3 / 2 : ℝ) ∧ D S < S ^ ε
  · obtain ⟨S, s1, s2, s3⟩ := hex
    have hS1 : 1 ≤ S := hX1.trans s1
    have hS : 0 < S := by linarith
    refine ⟨S ^ (4 / 3 + 2 * ε + 2 * δ), ?_, ?_, fun t t1 t2 => ?_⟩
    · calc X ≤ S := s1
        _ = S ^ (1 : ℝ) := (Real.rpow_one S).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hS1 (by linarith)
    · calc _ ≤ (X ^ (3 / 2 : ℝ)) ^ (4 / 3 + 2 * ε + 2 * δ) :=
            Real.rpow_le_rpow hS.le s2 (by linarith)
        _ = X ^ (2 + 3 * ε + 3 * δ) := by rw [← Real.rpow_mul hX.le]; congr 1; ring
    · refine ((h1 S s1) s3).1 t t1 (t2.trans ?_)
      rw [← Real.rpow_mul hS.le]
      exact Real.rpow_le_rpow_of_exponent_le hS1 (by nlinarith [mul_pos hε hδ])
  · push Not at hex
    refine ⟨X, le_rfl, ?_, fun t t1 t2 => hex t t1 (t2.trans (mono (by linarith)))⟩
    calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ _ := mono (by linarith)

end Hubbard.Products
