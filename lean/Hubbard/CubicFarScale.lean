module

public import Hubbard.CubicFarSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Superpolynomial decay of the discarded pair contractions

The estimate is uniform for real outer scales. Any fixed positive
separation exponent works, in particular the quarter power of the
outer scale used by the replacement.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Filter Many

variable {p : Model} {m L n : ℕ} {R C c δ : ℝ}

theorem far_absorb (p : Model) (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ d n : ℕ, (d:ℝ) ≤ C * Real.log R → c * R^δ ≤ (n:ℝ) →
      R^d * rate p ^ n ≤ 1 := by
  have hr := Real.log_neg (rate_pos p) (rate_lt_one p)
  have h := (isLittleO_log_rpow_rpow_atTop 2 hδ).bound
    (div_pos (mul_pos hc (neg_pos.mpr hr)) hC)
  filter_upwards [h,eventually_ge_atTop 1] with R hR h1
  intro d n hd hn
  have hp : 0 < R := zero_lt_one.trans_le h1
  change ‖Real.log R ^ (2:ℝ)‖ ≤ c * -Real.log (rate p) / C * ‖R ^ δ‖ at hR
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hp.le _)] at hR
  have hl : C * Real.log R ^ 2 ≤ c * -Real.log (rate p) * R^δ :=
    (mul_le_mul_of_nonneg_left hR hC.le).trans_eq (by field_simp)
  have hh : (d:ℝ) * Real.log R + (n:ℝ) * Real.log (rate p) ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_right hd (Real.log_nonneg h1),
      mul_le_mul_of_nonpos_right hn hr.le]
  have he := Real.exp_le_one_iff.mpr hh
  rwa [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp,
    Real.exp_log (rate_pos p)] at he

theorem far_prefactor (N : ℕ) (hR : 32 ≤ R) (hs : siteNorm p ≤ R)
    (hb : momentumBound p ≤ R) (hh : 2*C+3 ≤ R) (hL : (L:ℝ) ≤ C*R) :
    R^N * farTotal p m L n ≤ R^(N+3*m+7) * rate p^n := by
  have hr : 1 ≤ R := by linarith
  have hr' : 0 ≤ R := by linarith
  have hx : 2*((L:ℝ)+1)+1 ≤ R^2 := by
    linarith [mul_le_mul_of_nonneg_right hh hr']
  have hx' : 2*(L:ℝ)+1 ≤ R^2 := by linarith
  have hp := momentumBound_pos p
  have hp' := zero_le_one.trans (one_le_siteNorm p)
  have hd := rate_pos p
  have hsq : Real.sqrt (momentumBound p * (2*((L:ℝ)+1)+1)) ≤ R^2 := by
    have hm : momentumBound p ≤ R^2 := hb.trans (by nlinarith)
    exact (Real.sqrt_le_sqrt (mul_le_mul hm hx (by positivity) (by positivity))).trans_eq
      (by rw [← sq, Real.sqrt_sq (sq_nonneg _)])
  unfold farTotal farCost
  calc
    _ ≤ R^N * ((R^2)^(m+2) * (R^2 * (R*rate p^n * R^m))) := by gcongr
    _ = _ := by
      rw [← pow_mul,show N+3*m+7 = N + 2*(m+2) + 2 + 1 + m by omega]
      simp only [pow_add,pow_one]
      ring

theorem farTotal_small (p : Model) (N : ℕ) (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ m L n : ℕ,
      (m:ℝ) ≤ C * Real.log R → (L:ℝ) ≤ C*R → c*R^δ ≤ (n:ℝ) →
      R^N * farTotal p m L n ≤ 1 := by
  filter_upwards [far_absorb p (show 0 < (N:ℝ)+3*C+7 by positivity) hc hδ,
    eventually_ge_atTop (32:ℝ), eventually_ge_atTop (siteNorm p),
    eventually_ge_atTop (momentumBound p),eventually_ge_atTop (2*C+3),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with R ha hR hs hb hh hlog
  intro m L n hm hL hn
  refine (far_prefactor N hR hs hb hh hL).trans (ha _ n ?_ hn)
  push_cast
  linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) N)]

def farRadius (D ℓ : ℝ) := ⌈D+(2*ℓ+3)⌉₊

theorem le_farRadius (D ℓ : ℝ) : D+(2*ℓ+3) ≤ (farRadius D ℓ:ℝ) := Nat.le_ceil _

theorem farRadius_small (p : Model) (N : ℕ) (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∀ (m : ℕ) (D ℓ : ℝ),
      (m:ℝ) ≤ C * Real.log R → 0 ≤ D → D ≤ C*R → 0 ≤ ℓ → ℓ ≤ C*R →
      R^N * farTotal p m (farRadius D ℓ) ⌊c*R^δ⌋₊ ≤ 1 := by
  have ht := (tendsto_rpow_atTop hδ).const_mul_atTop hc
  filter_upwards [farTotal_small p N (show 0 < 3*C+4 by positivity)
      (show 0 < c/2 by positivity) hδ, ht.eventually_ge_atTop 2,
      eventually_ge_atTop 1] with R h hs hR
  intro m D ℓ hm hD hD' hℓ hℓ'
  refine h _ _ _ (hm.trans (mul_le_mul_of_nonneg_right (by linarith)
    (Real.log_nonneg hR))) ?_ ?_
  · unfold farRadius
    linarith [Nat.ceil_lt_add_one (show 0 ≤ D+(2*ℓ+3) by positivity)]
  · change 2 ≤ c*R^δ at hs
    linarith [Nat.lt_floor_add_one (c*R^δ)]

end Hubbard.Line.Cubic
