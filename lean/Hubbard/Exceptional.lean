/-
Portions adapted from Conseq2.lean in feixukeji/heisenberg-spin-superdiffusion.
Copyright 2026 Xulei Sun. Released under the Apache License 2.0.
Modified for the finite-temperature Hubbard estimates and Lean 4.36.
-/
module

public import Hubbard.Powers

/-!
# The exceptional set (Section 4.4)
-/

@[expose] public section

open Filter Topology MeasureTheory

namespace Hubbard

variable {D : ℝ → ℝ}

/-- exceptional times `𝔅_ε = {t > 0 : D(t) < t^ε}` -/
def Bad (D : ℝ → ℝ) (ε : ℝ) : Set ℝ := {t | 0 < t ∧ D t < t ^ ε}

lemma tD_lt_of_bad {ε t : ℝ} (h : t ∈ Bad D ε) : tD D t < t ^ (1 + ε) := by
  rw [Real.rpow_add h.1, Real.rpow_one]
  exact mul_lt_mul_of_pos_left h.2 h.1

lemma bad_iff {ε t : ℝ} : t ∈ Bad D ε ↔ 0 < t ∧ tD D t < t ^ (1 + ε) := by
  refine ⟨fun h => ⟨h.1, tD_lt_of_bad h⟩, fun h => ⟨h.1, ?_⟩⟩
  have h2 := h.2
  rw [Real.rpow_add h.1, Real.rpow_one] at h2
  exact lt_of_mul_lt_mul_left h2 h.1.le

lemma ev_const_le (C : ℝ) {a : ℝ} (ha : 0 < a) : ∀ᶠ T : ℝ in atTop, C ≤ T ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop C

namespace Motion

/-- `p a ≤ p b + p |a - b|` for `p = E^{1/2}` -/
lemma p_le (h : Motion D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (tD D a) ≤ Real.sqrt (tD D b) + Real.sqrt (tD D |a - b|) := by
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (by linarith)]
    have := h.sub b (a - b) hb (by linarith)
    rwa [add_sub_cancel] at this
  · rw [abs_of_nonpos (by linarith), neg_sub]
    have := h.rev a (b - a) ha (by linarith)
    rwa [add_sub_cancel] at this

/-- `p |a - b| ≤ p a + p b` -/
lemma p_abs_le (h : Motion D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (tD D |a - b|) ≤ Real.sqrt (tD D a) + Real.sqrt (tD D b) := by
  rcases le_total b a with hab | hab
  · rw [abs_of_nonneg (by linarith)]
    have := h.rev (a - b) b (by linarith) hb
    rwa [sub_add_cancel] at this
  · rw [abs_of_nonpos (by linarith), neg_sub]
    have := h.rev (b - a) a (by linarith) ha
    rw [sub_add_cancel] at this; linarith

lemma measurable_bad (h : Motion D) (ε T : ℝ) (hε : 0 < ε) :
    MeasurableSet (Bad D ε ∩ Set.Icc 0 T) := by
  have : Bad D ε = Set.Ioi 0 ∩ {t | tD D t < t ^ (1 + ε)} := by
    ext t; exact bad_iff
  rw [this]
  refine (measurableSet_Ioi.inter ?_).inter measurableSet_Icc
  exact measurableSet_lt h.cont.measurable
    (Real.continuous_rpow_const (by linarith)).measurable

/-- Pack disjoint translates of any measurable set where the norm is small.
Indexing from zero also handles `W(T) < 3r`, without an asymptotic floor estimate. -/
theorem packing (h : Motion D) {B : Set ℝ} {T₁ R₁ : ℝ}
    (hT₁0 : 0 ≤ T₁) (hR₁0 : 0 < R₁) (hmeasB : MeasurableSet B)
    (hBsub : B ⊆ Set.Icc 0 T₁) (hBp : ∀ t ∈ B, Real.sqrt (tD D t) ≤ R₁) :
    Real.sqrt (Estar D T₁) * (volume B).toReal ≤ 6 * T₁ * R₁ := by
  let R₂ := Real.sqrt (Estar D T₁)
  have hR₂0 := Real.sqrt_nonneg (Estar D T₁)
  set m₁ := ⌊R₂ / (3 * R₁)⌋₊ with hm₁
  have hm2 : (m₁ : ℝ) * (3 * R₁) ≤ R₂ := by
    have := Nat.floor_le (a := R₂ / (3 * R₁)) (by positivity)
    rwa [le_div_iff₀ (by positivity)] at this
  have hm3 : R₂ / (3 * R₁) ≤ (m₁ : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  -- times `t_m` with `p(t_m) = 3 m R₁`
  have hex : ∀ m : ℕ, m ≤ m₁ → ∃ t, 0 ≤ t ∧ t ≤ T₁ ∧ Real.sqrt (tD D t) = m * (3 * R₁) := by
    intro m hm
    obtain ⟨tm, t0, t1, tE⟩ := h.exists_max hT₁0
    have hc : ContinuousOn (fun t => Real.sqrt (tD D t)) (Set.Icc 0 tm) :=
      (Real.continuous_sqrt.comp h.cont).continuousOn
    have hmem : (m : ℝ) * (3 * R₁) ∈ Set.Icc (Real.sqrt (tD D 0)) (Real.sqrt (tD D tm)) := by
      rw [E_zero, Real.sqrt_zero, tE]
      refine ⟨by positivity, le_trans ?_ hm2⟩
      have : (m : ℝ) ≤ m₁ := by exact_mod_cast hm
      gcongr
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc t0 hc hmem
    exact ⟨t, ht.1, ht.2.trans t1, hte⟩
  choose! τ hτ0 hτ1 hτ2 using hex
  set S : ℕ → Set ℝ := fun m => (fun x => x + (-τ m)) ⁻¹' B with hS
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 0 m₁) : Set ℕ) S := by
    have key : ∀ m n : ℕ, m ≤ m₁ → n ≤ m₁ → n < m → Disjoint (S m) (S n) := by
      intro m n hm hn hnm
      rw [Set.disjoint_left]
      intro x hxm hxn
      have hxm' : x + -τ m ∈ B := hxm
      have hxn' : x + -τ n ∈ B := hxn
      have a1 := h.p_le (hτ0 m hm) (hτ0 n hn)
      have a2 := h.p_abs_le (hBsub hxn').1 (hBsub hxm').1
      have e : x + -τ n - (x + -τ m) = τ m - τ n := by ring
      rw [e] at a2
      rw [hτ2 m hm, hτ2 n hn] at a1
      have a3 := hBp _ hxm'; have a4 := hBp _ hxn'
      have a5 : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
      nlinarith
    intro m hm n hn hne
    have hm' := Finset.mem_Icc.1 (Finset.mem_coe.1 hm)
    have hn' := Finset.mem_Icc.1 (Finset.mem_coe.1 hn)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (key n m hn'.2 hm'.2 hlt).symm
    · exact key m n hm'.2 hn'.2 hlt
  have hSmeas : ∀ m, volume (S m) = volume B := fun m => measure_preimage_add_right _ _ _
  have hunion : (⋃ m ∈ Finset.Icc 0 m₁, S m) ⊆ Set.Icc 0 (2 * T₁) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨m, hm, hxm⟩ := hx
    have hm' := Finset.mem_Icc.1 hm
    have h3 := hBsub hxm
    have h4 := hτ0 m hm'.2; have h5 := hτ1 m hm'.2
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hsum : ((m₁ : ENNReal) + 1) * volume B ≤ ENNReal.ofReal (2 * T₁) := by
    calc ((m₁ : ENNReal) + 1) * volume B = ∑ m ∈ Finset.Icc 0 m₁, volume (S m) := by
          simp [hSmeas, Nat.card_Icc, nsmul_eq_mul]
      _ = volume (⋃ m ∈ Finset.Icc 0 m₁, S m) :=
          (measure_biUnion_finset hdisj fun m _ =>
            (measurable_id.add_const _) hmeasB).symm
      _ ≤ volume (Set.Icc 0 (2 * T₁)) := measure_mono hunion
      _ = _ := by rw [Real.volume_Icc, sub_zero]
  have hreal : ((m₁ : ℝ) + 1) * (volume B).toReal ≤ 2 * T₁ := by
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_one,
      ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by linarith)] at h3
  have hb := (mul_le_mul_of_nonneg_right hm3 (ENNReal.toReal_nonneg (a := volume B))).trans hreal
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hb
  change R₂ * _ ≤ _
  linarith

end Motion

namespace Products

/-- At the upper endpoint of the exceptional set continuity gives a weak
inequality. Keep the constant here to avoid a loss in the measure exponent. -/
theorem bad_large (h : Products D) (ε : ℝ) :
    ∃ d > (0 : ℝ), ∃ e > (0 : ℝ), ∀ᶠ T in atTop, tD D T ≤ T ^ (1 + ε) →
      d * T ^ (1/2 - ε) ≤ Dstar D T ∧ e * T ^ (3/2 * (1 - ε)) ≤ Estar D T := by
  obtain ⟨c, hc, hp⟩ := h.bounds
  refine ⟨c, hc, c ^ (3/2 : ℝ), by positivity, ?_⟩
  filter_upwards [hp, eventually_gt_atTop (0 : ℝ)] with T ⟨h₁, h₂⟩ hT hbad
  constructor
  · have hd : D T ≤ T ^ ε := by
      rw [Real.rpow_add hT, Real.rpow_one] at hbad
      exact le_of_mul_le_mul_left hbad hT
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hT ε)
    rw [mul_assoc, ← Real.rpow_add hT, sub_add_cancel, mul_comm (Dstar D T)]
    exact h₁.trans (mul_le_mul_of_nonneg_right hd (h.Dstar_nonneg hT.le))
  · have he := h.Estar_nonneg hT.le
    have h3 : c * T ^ (1 - ε) ≤ Estar D T ^ (2/3 : ℝ) := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hT (1 + ε))
      rw [mul_assoc, ← Real.rpow_add hT, show 1 - ε + (1 + ε) = 2 by ring,
          Real.rpow_two, mul_comm (Estar D T ^ (2/3 : ℝ))]
      exact h₂.trans (mul_le_mul_of_nonneg_right hbad (by positivity))
    have h4 := Real.rpow_le_rpow (by positivity) h3 (by norm_num : (0:ℝ) ≤ 3/2)
    rw [Real.mul_rpow hc.le (by positivity), ← Real.rpow_mul hT.le, ← Real.rpow_mul he,
        mul_comm (1 - ε), show (2/3 : ℝ) * (3/2) = 1 by norm_num, Real.rpow_one] at h4
    exact h4

/-- Theorem 1.1, exceptional times. The estimate is sublinear for `ε < 1/5`.
Above that range the same inequality is valid but no longer sublinear. -/
theorem bad_measure (h : Products D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ᶠ T in atTop, volume (Bad D ε ∩ Set.Icc 0 T) ≤
      ENNReal.ofReal (C * T ^ (3 / 4 + 5 / 4 * ε)) := by
  obtain ⟨_, _, e, he, hlarge⟩ := h.bad_large ε
  let C := max 1 (6 / Real.sqrt e)
  have hC : 1 ≤ C := le_max_left ..
  have hC' : 6 ≤ Real.sqrt e * C := by
    rw [mul_comm, ← div_le_iff₀ (by positivity)]
    exact le_max_right ..
  refine ⟨C, by linarith, ?_⟩
  have ev := (tendsto_rpow_atTop (y := 3 / 4) (by norm_num)).eventually
    (eventually_forall_ge_atTop.2 hlarge)
  filter_upwards [ev, eventually_ge_atTop (1 : ℝ)] with T h2 hT1
  have hT : 0 < T := by linarith
  set B := Bad D ε ∩ Set.Icc 0 T with hB
  rcases Set.eq_empty_or_nonempty B with hBe | hBne
  · rw [hBe]; simp
  have hBb : BddAbove B := ⟨T, fun t ht => ht.2.2⟩
  set T₁ := sSup B with hT₁
  have hT₁T : T₁ ≤ T := csSup_le hBne fun t ht => ht.2.2
  have hBsub : B ⊆ Set.Icc 0 T₁ := fun t ht => ⟨ht.2.1, le_csSup hBb ht⟩
  by_cases hcase : T₁ ≤ T ^ (3 / 4 : ℝ)
  · calc volume B ≤ volume (Set.Icc 0 T₁) := measure_mono hBsub
      _ = ENNReal.ofReal T₁ := by rw [Real.volume_Icc, sub_zero]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hcase.trans
        ((Real.rpow_le_rpow_of_exponent_le hT1 (by linarith : (3:ℝ)/4 ≤ 3/4 + 5/4 * ε)).trans
          (le_mul_of_one_le_left (by positivity) hC)))
  push Not at hcase
  have hT₁0 := (Real.rpow_pos_of_pos hT (3/4)).trans hcase
  -- the upper bound at `T₁` by continuity
  have hET₁ : tD D T₁ ≤ T₁ ^ (1 + ε) := by
    have hcl : IsClosed {t : ℝ | tD D t ≤ t ^ (1 + ε)} :=
      isClosed_le h.cont (Real.continuous_rpow_const (by linarith))
    have hsub : B ⊆ {t : ℝ | tD D t ≤ t ^ (1 + ε)} := fun t ht => (tD_lt_of_bad ht.1).le
    exact (hcl.closure_subset_iff.2 hsub) (csSup_mem_closure hBne hBb)
  have hEs := (h2 T₁ hcase.le hET₁).2
  set R₁ := T₁ ^ ((1 + ε) / 2) with hR₁
  set R₂ := Real.sqrt (Estar D T₁) with hR₂
  have hR₁0 : 0 < R₁ := Real.rpow_pos_of_pos hT₁0 _
  have hR₁sq : R₁ ^ 2 = T₁ ^ (1 + ε) := by
    rw [hR₁, ← Real.rpow_natCast, ← Real.rpow_mul hT₁0.le]; congr 1; push_cast; ring
  let P := T₁ ^ (3 / 4 * (1 - ε))
  have hP0 : 0 < P := Real.rpow_pos_of_pos hT₁0 _
  have hR₂l : Real.sqrt e * P ≤ R₂ := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt he.le]
    have hs : P ^ 2 = T₁ ^ (3/2 * (1 - ε)) := by
      unfold P
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT₁0.le]
      congr 1
      push_cast
      ring
    rw [hs]
    exact hEs
  have hBp : ∀ t ∈ B, Real.sqrt (tD D t) ≤ R₁ := by
    intro t ht
    rw [Real.sqrt_le_left hR₁0.le, hR₁sq]
    refine (tD_lt_of_bad ht.1).le.trans ?_
    have := (hBsub ht)
    exact Real.rpow_le_rpow this.1 this.2 (by linarith)
  have h6 := h.packing hT₁0.le hR₁0 (h.measurable_bad ε T hε) hBsub hBp
  have hBfin : volume B ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hBsub)
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  set vB := (volume B).toReal with hvB
  have hvB' : volume B = ENNReal.ofReal vB := (ENNReal.ofReal_toReal hBfin).symm
  rw [hvB']
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow : T₁ * R₁ = P * T₁ ^ (3 / 4 + 5 / 4 * ε) := by
    calc _ = T₁ ^ (1:ℝ) * T₁ ^ ((1 + ε) / 2) := by rw [Real.rpow_one, hR₁]
      _ = _ := by
        unfold P
        rw [← Real.rpow_add hT₁0, ← Real.rpow_add hT₁0]
        congr 1
        ring
  have hvB0 : 0 ≤ vB := ENNReal.toReal_nonneg
  apply le_of_mul_le_mul_left _ (mul_pos (Real.sqrt_pos.2 he) hP0)
  calc
    _ ≤ R₂ * vB := mul_le_mul_of_nonneg_right hR₂l hvB0
    _ ≤ 6 * T₁ * R₁ := h6
    _ = 6 * (P * T₁ ^ (3 / 4 + 5 / 4 * ε)) := by rw [mul_assoc, hpow]
    _ ≤ (Real.sqrt e * C) * (P * T ^ (3 / 4 + 5 / 4 * ε)) := by gcongr
    _ = _ := by ring

end Products
end Hubbard
