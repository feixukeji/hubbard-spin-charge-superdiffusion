module

public import Hubbard.Motion

/-!
# The two scales in Section 4.4

The input is the current-test criterion of Section 4.3 and its separate linear
bound. All constants are independent of the observation time and the test scale.
No rounding of the scale or loss in the power is needed.
-/

@[expose] public section

open Filter MeasureTheory
namespace Hubbard

/-- The analytic input to Section 4.4. We may take the smaller of the
constants in the direct linear lower bound and the current test. -/
structure Criterion (D : ℝ → ℝ) : Prop extends Motion D where
  test : ∃ a > (0 : ℝ), ∃ k > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ᶠ T in atTop,
    a ≤ D T ∧ ∀ R, R₀ ≤ R → Estar D R * Estar D T ≤ k * R ^ 3 →
      a * T ^ 2 ≤ R * tD D T

/-- The two product inequalities of Section 4.4. -/
structure Products (D : ℝ → ℝ) : Prop extends Motion D where
  bounds : ∃ c > (0 : ℝ), ∀ᶠ T in atTop,
    c * T ^ (1/2 : ℝ) ≤ D T * Dstar D T ∧
    c * T ^ 2 ≤ tD D T * Estar D T ^ (2/3 : ℝ)

variable {D : ℝ → ℝ}

/-- Both scale choices can use the same constant. -/
private lemma scale_constant {k : ℝ} (hk : 0 < k) :
    ∃ C : ℝ, 1 ≤ C ∧ 1 ≤ k * C ^ 2 ∧ 1 ≤ k * C ^ 3 := by
  let C := 1 + k⁻¹
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  have h₁ : 1 ≤ k * C := by
    dsimp [C]
    rw [mul_add, mul_inv_cancel₀ hk.ne']
    linarith
  have h₂ : 1 ≤ k * C ^ 2 := by
    rw [sq, ← mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h₁ hC
  refine ⟨C, hC, h₂, ?_⟩
  rw [pow_succ, ← mul_assoc]
  exact one_le_mul_of_one_le_of_one_le h₂ hC

/-- Use the direct bound when the test length overshoots the observation time. -/
lemma Criterion.scales (h : Criterion D) :
    ∃ a > (0 : ℝ), ∃ k > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ᶠ T in atTop,
      a ≤ D T ∧ ∀ R, R₀ ≤ R → (R ≤ T → Estar D R * Estar D T ≤ k * R ^ 3) →
        a * T ^ 2 ≤ R * tD D T := by
  obtain ⟨a, ha, k, hk, R₀, hR₀, ht⟩ := h.test
  refine ⟨a, ha, k, hk, R₀, hR₀, ?_⟩
  filter_upwards [ht, eventually_gt_atTop (0 : ℝ)] with T htest hT
  refine ⟨htest.1, fun R hR hif => ?_⟩
  rcases le_total R T with hRT | hTR
  · exact htest.2 R hR (hif hRT)
  calc a * T ^ 2 = T * (T * a) := by ring
    _ ≤ R * tD D T := by
      unfold tD
      have := htest.1
      have := hR₀.trans_le hR
      gcongr

theorem Criterion.products (h : Criterion D) : Products D := by
  obtain ⟨a, ha, k, hk, R₀, hR₀, ht⟩ := h.scales
  obtain ⟨C, hC, h₂, h₃⟩ := scale_constant hk
  have hc : 0 < C := by linarith
  refine ⟨h.toMotion, a / C, by positivity, ?_⟩
  have ev₁ : Tendsto (fun T : ℝ => a * T ^ (1/2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop ha
  have ev₂ : Tendsto (fun T : ℝ => (a * T) ^ (2/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_id.const_mul_atTop ha)
  filter_upwards [ht, ev₁.eventually_ge_atTop R₀, ev₂.eventually_ge_atTop R₀,
    eventually_gt_atTop (0 : ℝ)] with T ⟨hD, htest⟩ hR₁ hR₂ hT
  have hDs := hD.trans (h.le_Dstar hT.le le_rfl)
  have hDs0 := ha.trans_le hDs
  have hEs : a * T ≤ Estar D T := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hD hT.le).trans (h.le_Estar hT.le le_rfl)
  have hEs0 := (mul_pos ha hT).trans_le hEs
  constructor
  · -- First scale, R = C D*(T) √T.
    let r := T ^ (1/2 : ℝ)
    let R := C * Dstar D T * r
    have hr : 0 < r := by dsimp [r]; positivity
    have hr2 : r ^ 2 = T := by rw [show r = Real.sqrt T from (Real.sqrt_eq_rpow _).symm,
      Real.sq_sqrt hT.le]
    have hR : R₀ ≤ R := hR₁.trans (mul_le_mul_of_nonneg_right
      (hDs.trans (le_mul_of_one_le_left hDs0.le hC)) hr.le)
    have H := htest R hR (by
      intro hRT
      have hRpos := hR₀.trans_le hR
      calc
        _ ≤ (R * Dstar D T) * (T * Dstar D T) :=
          mul_le_mul (h.Estar_le_mul hRpos.le hRT) (h.Estar_le_mul hT.le le_rfl)
            hEs0.le (by positivity)
        _ = 1 * (R * (Dstar D T ^ 2 * T)) := by ring
        _ ≤ (k * C ^ 2) * (R * (Dstar D T ^ 2 * T)) := by gcongr
        _ = k * R ^ 3 := by
          calc _ = k * R * ((C * Dstar D T) ^ 2 * T) := by ring
            _ = k * R * R ^ 2 := by rw [show R = C * Dstar D T * r from rfl,
              mul_pow (C * Dstar D T) r, hr2]
            _ = _ := by ring)
    apply le_of_mul_le_mul_left _ (show 0 < C * T * r by positivity)
    calc
      C * T * r * (a / C * r) = a * T * r ^ 2 := by field_simp
      _ = a * T ^ 2 := by rw [hr2]; ring
      _ ≤ R * tD D T := H
      _ = C * T * r * (D T * Dstar D T) := by unfold tD R; ring
  · -- Second scale, R = C E*(T)^(2/3).
    let r := Estar D T ^ (2/3 : ℝ)
    have hr : 0 < r := by unfold r; positivity
    have hr3 : r ^ 3 = Estar D T ^ 2 := by
      unfold r
      rw [← Real.rpow_natCast, ← Real.rpow_mul hEs0.le, ← Real.rpow_natCast]
      norm_num
    have hR : R₀ ≤ C * r := hR₂.trans ((Real.rpow_le_rpow (by positivity) hEs
      (by norm_num : (0:ℝ) ≤ 2/3)).trans (le_mul_of_one_le_left hr.le hC))
    have H := htest (C * r) hR (by
      intro hRT
      calc
        _ ≤ Estar D T * Estar D T :=
          mul_le_mul_of_nonneg_right (h.Estar_mono (by positivity) hRT) hEs0.le
        _ = 1 * r ^ 3 := by rw [hr3, one_mul, sq]
        _ ≤ (k * C ^ 3) * r ^ 3 := by gcongr
        _ = k * (C * r) ^ 3 := by ring)
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    exact H.trans_eq (by unfold r; ring)

/-- The running maxima have the full powers `1/4` and `6/5`. -/
theorem Products.maxima (h : Products D) :
    ∃ d > (0 : ℝ), ∃ e > (0 : ℝ), ∀ᶠ T in atTop,
      d * T ^ (1/4 : ℝ) ≤ Dstar D T ∧ e * T ^ (6/5 : ℝ) ≤ Estar D T := by
  obtain ⟨c, hc, hb⟩ := h.bounds
  refine ⟨Real.sqrt c, by positivity, c ^ (3/5 : ℝ), by positivity, ?_⟩
  filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with T ⟨h₁, h₂⟩ hT
  constructor
  · have hd := h.Dstar_nonneg hT.le
    apply le_of_pow_le_pow_left₀ (show (2 : ℕ) ≠ 0 by decide) hd
    rw [mul_pow, Real.sq_sqrt hc.le, ← Real.rpow_natCast, ← Real.rpow_mul hT.le,
      show (1/4 : ℝ) * ↑(2 : ℕ) = 1/2 by norm_num, sq]
    exact h₁.trans (mul_le_mul_of_nonneg_right (h.le_Dstar hT.le le_rfl) hd)
  · have he := h.Estar_nonneg hT.le
    have hpow : c * T ^ 2 ≤ Estar D T ^ (5/3 : ℝ) := by
      refine h₂.trans ?_
      calc _ ≤ Estar D T * Estar D T ^ (2/3 : ℝ) := by
                gcongr
                exact h.le_Estar hT.le le_rfl
        _ = _ := by
          rw [show (5/3 : ℝ) = 1 + 2/3 by norm_num,
              Real.rpow_add_of_nonneg he (by norm_num) (by norm_num), Real.rpow_one]
    have hh := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0:ℝ) ≤ 3/5)
    rw [Real.mul_rpow hc.le (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hT.le,
      ← Real.rpow_mul he] at hh
    norm_num at hh ⊢
    exact hh

/-- The averaged and maximum lower bounds of Theorem 1.1, conditional on
Section 4.3. The same positive constant works for all three lower bounds. -/
theorem Criterion.averages (h : Criterion D) :
    ∃ c > (0 : ℝ), ∀ᶠ T in atTop,
      c * T ^ (6/5 : ℝ) ≤ 1 / T * (∫ t in (0 : ℝ)..T, tD D t) ∧
      1 / T * (∫ t in (0 : ℝ)..T, tD D t) ≤ Estar D T ∧
      c * T ^ (1/4 : ℝ) ≤ Dstar D T ∧
      c * T ^ (1/5 : ℝ) ≤ 1 / T * (∫ t in T..(2*T), D t) := by
  obtain ⟨d, hd, e, he, hmax⟩ := h.products.maxima
  let c := min d (e / 64)
  have hcd : c ≤ d := min_le_left ..
  have hce : c ≤ e / 64 := min_le_right ..
  refine ⟨c, by unfold c; positivity, ?_⟩
  filter_upwards [hmax, eventually_gt_atTop (0 : ℝ)] with T ⟨hD, hE⟩ hT
  have hb : (64 * c) * T ^ (6/5 : ℝ) ≤ Estar D T :=
    (mul_le_mul_of_nonneg_right (by linarith : 64 * c ≤ e) (by positivity)).trans hE
  refine ⟨?_, ?_, (mul_le_mul_of_nonneg_right hcd (by positivity)).trans hD, ?_⟩
  · have hav := h.any_interval (le_refl 0) hT
    rw [zero_add] at hav
    rw [one_div_mul_eq_div, le_div_iff₀ hT]
    refine le_trans ?_ hav
    have he0 := h.Estar_nonneg hT.le
    linarith [mul_le_mul_of_nonneg_left hb hT.le, mul_nonneg hT.le he0]
  · have hup := intervalIntegral.integral_mono_on (μ := volume) (f := tD D)
      (g := fun _ => Estar D T) hT.le (h.cont.intervalIntegrable _ _) (by simp)
      (fun _ ht => h.le_Estar ht.1 ht.2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hup
    rw [one_div_mul_eq_div, div_le_iff₀ hT, mul_comm]
    exact hup
  · refine le_trans ?_ (h.dyadic_average hT)
    rw [le_div_iff₀ (by positivity)]
    have heq : T ^ (6/5 : ℝ) = T ^ (1/5 : ℝ) * T := by
      rw [show (6/5 : ℝ) = 1/5 + 1 by norm_num, Real.rpow_add hT, Real.rpow_one]
    rw [heq] at hb
    linarith

end Hubbard
