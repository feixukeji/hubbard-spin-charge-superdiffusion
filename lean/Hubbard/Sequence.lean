/-
Portions adapted from Conseq3.lean in feixukeji/heisenberg-spin-superdiffusion.
Copyright 2026 Xulei Sun. Released under the Apache License 2.0.
Modified for the finite-temperature Hubbard estimates and Lean 4.36.
-/
module

public import Hubbard.Exceptional
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Large values on a sequence (Section 4.4) -/

@[expose] public section

open Filter Topology MeasureTheory

namespace Hubbard.Criterion

variable {D : ℝ → ℝ}

/-- Proposition 4.3(d), including the average at the same time. -/
theorem larger_exponent (h : Criterion D) {b θ : ℝ} (hb : 1 / 5 ≤ b) (hb2 : b < 2 - Real.sqrt 3)
    (hθ : 1 / (1 - 2 * b) < θ) :
    ∀ᶠ X in atTop, ∃ t, X ≤ t ∧ t ≤ X ^ θ ∧ t ^ b ≤ D t ∧
      t ^ b / 64 ≤ 1 / t * ∫ s in t..(2 * t), D s := by
  have h3 : (1.7 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hb3 : b < 0.3 := by linarith
  have h12 : 0 < 1 - 2 * b := by linarith
  have hθ0 : 0 < θ := lt_trans (by positivity) hθ
  have hθ1 : 1 < θ := by
    refine lt_of_le_of_lt ?_ hθ
    rw [le_div_iff₀ h12]; linarith
  have hθ2 : 2 / θ < 2 * (1 - 2 * b) := by
    rw [div_lt_iff₀ hθ0]
    rw [div_lt_iff₀ h12] at hθ; nlinarith
  -- choice of `λ`
  have l1 : (1 + b + 2 / θ) / 3 < 1 - b := by linarith
  have l2 : (1 + b) / (2 - b) < 1 - b := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [mul_pos (by linarith : 0 < 2 - Real.sqrt 3 - b) (by linarith : 0 < 2 + Real.sqrt 3 - b)]
  obtain ⟨l, hl1, hl2⟩ := exists_between (max_lt l1 l2)
  have hla : 1 + b + 2 / θ < 3 * l := by linarith [(le_max_left _ _).trans_lt hl1]
  have hlb : (1 + b) * l + (1 + b) < 3 * l := by
    have := (le_max_right _ _).trans_lt hl1
    rw [div_lt_iff₀ (by linarith)] at this; linarith
  have hl0 : 0 < l :=
    lt_trans (div_pos (by linarith) (by linarith)) ((le_max_right _ _).trans_lt hl1)
  set m := max (2 / θ) ((1 + b) * l) with hm
  have hmγ : m + (1 + b) < 3 * l := by
    rcases max_cases (2 / θ) ((1 + b) * l) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [hm, e] <;> linarith
  -- what is needed for `T = X^θ`
  obtain ⟨a, ha, k, hk, R₀, _, ht⟩ := h.test
  obtain ⟨K, hK, hq⟩ := h.quad
  let C := max K 1
  have hC : 1 ≤ C := le_max_right ..
  have hC0 : 0 < C := by linarith
  have hT := ht.and <| (ev_const_le (C ^ 2 / k) (by linarith : 0 < 3 * l - (m + (1 + b)))).and <|
    (ev_const_le R₀ hl0).and <|
    ((tendsto_rpow_atTop (by linarith : 0 < 1 - b - l)).eventually_gt_atTop (1 / a)).and <|
    (eventually_ge_atTop (1 : ℝ))
  filter_upwards [(tendsto_rpow_atTop hθ0).eventually hT, eventually_ge_atTop (1 : ℝ)]
    with X ⟨⟨_, k2⟩, kG, kL, kC, hT1⟩ hX1
  have hX : 0 < X := by linarith
  -- it is enough to find one `t` with `t^b ≤ D t`
  suffices hsuff : ∃ t, X ≤ t ∧ t ≤ X ^ θ ∧ t ^ b ≤ D t by
    obtain ⟨t, t1, t2, t3⟩ := hsuff
    have ht : 0 < t := by linarith
    refine ⟨t, t1, t2, t3, le_trans ?_ (h.avg_ge ht)⟩
    gcongr
  by_contra hcon
  push Not at hcon
  set T := X ^ θ with hTdef
  have hT0 : 0 < T := by linarith
  have hXT : X ≤ T := by
    rw [hTdef]
    calc X = X ^ (1 : ℝ) := (Real.rpow_one X).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX1 hθ1.le
  have hX2 : X ^ 2 = T ^ (2 / θ) := by
    rw [hTdef, ← Real.rpow_mul hX.le, mul_div_cancel₀ _ hθ0.ne', ← Real.rpow_natCast]; norm_num
  -- For times before X, absorb the current norm into the constant C.
  have hE : ∀ S, 0 ≤ S → S ≤ T → ∀ c, T ^ (2 / θ) ≤ c → S ^ (1 + b) ≤ c →
      Estar D S ≤ C * c := by
    intro S hS hST c c1 c2
    refine Motion.Estar_le hS fun u hu0 hu1 => ?_
    by_cases huX : u ≤ X
    · refine (hq u hu0).trans ?_
      have hK' : K ≤ C := le_max_left ..
      rw [← hX2] at c1
      exact mul_le_mul hK' ((pow_le_pow_left₀ hu0 huX 2).trans c1) (sq_nonneg _) hC0.le
    · rw [not_le] at huX
      have hu : 0 < u := hX.trans huX
      have h1 := (hcon u huX.le (hu1.trans hST)).le
      refine le_trans ?_ (c2.trans (le_mul_of_one_le_left
        (le_trans (by positivity) c1) hC))
      calc tD D u ≤ u * u ^ b := by unfold tD; gcongr
        _ = u ^ (1 + b) := by rw [Real.rpow_add hu, Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow hu0 hu1 (by linarith)
  have hET : Estar D T ≤ C * T ^ (1 + b) :=
    hE T hT0.le le_rfl _ (Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)) le_rfl
  -- Use the real test length P = T^l.
  set P := T ^ l with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hT1 hl0.le
  have hPT : P ≤ T := by
    calc P ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
      _ = T := Real.rpow_one T
  have hP0 : 0 < P := by linarith
  have hEP : Estar D P ≤ C * T ^ m := by
    refine hE P hP0.le hPT _ (Real.rpow_le_rpow_of_exponent_le hT1 (le_max_left _ _)) ?_
    rw [hP, ← Real.rpow_mul hT0.le, mul_comm l]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (le_max_right _ _)
  have hcond : Estar D P * Estar D T ≤ k * P ^ 3 := by
    have he := h.Estar_nonneg hT0.le
    rw [div_le_iff₀ hk] at kG
    calc _ ≤ (C * T ^ m) * (C * T ^ (1 + b)) := by gcongr
      _ = C ^ 2 * (T ^ m * T ^ (1 + b)) := by ring
      _ ≤ (T ^ (3 * l - (m + (1 + b))) * k) * (T ^ m * T ^ (1 + b)) := by gcongr
      _ = k * (T ^ (3 * l - (m + (1 + b))) * (T ^ m * T ^ (1 + b))) := by ring
      _ = k * P ^ 3 := by
        rw [← Real.rpow_add hT0 m, ← Real.rpow_add hT0, sub_add_cancel, hP, ← Real.rpow_natCast,
          ← Real.rpow_mul hT0.le]
        push_cast
        rw [mul_comm (3:ℝ)]
  have hfin := k2 P kL hcond
  have hup := tD_lt_of_bad (D := D) (ε := b) (t := T) ⟨hT0, hcon T hXT le_rfl⟩
  have e3 : T ^ 2 = T ^ (1 + b) * T ^ (1 - b - l) * P := by
    rw [hP, ← Real.rpow_add hT0, ← Real.rpow_add hT0, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [div_lt_iff₀ ha] at kC
  have hq' : 0 < T ^ (1 + b) * P := by positivity
  have hf := hfin.trans_lt (mul_lt_mul_of_pos_left hup hP0)
  rw [e3] at hf
  linarith [mul_lt_mul_of_pos_left kC hq']

/-- The logarithmic upper growth exponent in Theorem 1.1. -/
theorem limsup_exponent (h : Criterion D) :
    ((2 - Real.sqrt 3 : ℝ) : EReal)
      ≤ limsup (fun t : ℝ => ((Real.log (D t) / Real.log t : ℝ) : EReal)) atTop := by
  have h3 : Real.sqrt 3 < 1.8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine le_of_forall_lt fun c hc => ?_
  obtain ⟨b, hcb, hb⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  have hb' : b < 2 - Real.sqrt 3 := EReal.coe_lt_coe_iff.1 hb
  set b1 := max b (1 / 5) with hb1
  have hb1' : b1 < 2 - Real.sqrt 3 := max_lt hb' (by linarith)
  have hev := h.larger_exponent (le_max_right b (1 / 5)) hb1'
    (θ := 1 / (1 - 2 * b1) + 1) (by linarith)
  refine lt_of_lt_of_le hcb (le_limsup_of_frequently_le' ?_)
  rw [frequently_atTop]
  intro a
  obtain ⟨X, hX1, hX2, hX3⟩ := (hev.and ((eventually_ge_atTop a).and
    (eventually_gt_atTop (1 : ℝ)))).exists
  obtain ⟨t, t1, _, t3, _⟩ := hX1
  have ht1 : 1 < t := hX3.trans_le t1
  refine ⟨t, hX2.trans t1, ?_⟩
  rw [EReal.coe_le_coe_iff, le_div_iff₀ (Real.log_pos ht1)]
  have h4 : t ^ b ≤ D t :=
    (Real.rpow_le_rpow_of_exponent_le ht1.le (le_max_left _ _)).trans t3
  have h5 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) b) h4
  rwa [Real.log_rpow (by linarith)] at h5

end Hubbard.Criterion
