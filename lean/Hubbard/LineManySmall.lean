module

public import Hubbard.LineMixing
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Absorption of the long-separation error for logarithmically many positions

The bound is uniform in the order, separation, and diameter. It uses
the actual decay rate of the infinite Gibbs state. The intermediate
estimate works for any strictly positive power of the scale.
-/

@[expose] public section
noncomputable section
open Filter

namespace Hubbard.Line.Many

variable (p : Model) {M C c δ : ℝ}

theorem log_sq_le_power (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ R : ℕ in atTop, C * Real.log R ^ 2 ≤ c * (R:ℝ)^δ := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 hδ).bound (div_pos hc hC)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with R hR
  change ‖Real.log R ^ (2:ℝ)‖ ≤ c / C * ‖(R:ℝ) ^ δ‖ at hR
  rw [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hR
  exact (mul_le_mul_of_nonneg_left hR hC.le).trans_eq (by field_simp)

theorem absorb_logarithmic_power (hC : 0 < C) (hc : 0 < c) (hδ : 0 < δ) :
    ∀ᶠ R : ℕ in atTop, ∀ d n : ℕ, (d:ℝ) ≤ C * Real.log R → c * (R:ℝ)^δ ≤ (n:ℝ) →
      (R:ℝ)^d * rate p ^ n ≤ 1 := by
  have hr := Real.log_neg (rate_pos p) (rate_lt_one p)
  have h := log_sq_le_power hC (mul_pos hc (neg_pos.mpr hr)) hδ
  filter_upwards [h,eventually_ge_atTop 1] with R hR h1
  intro d n hd hn
  have he : 1 ≤ (R:ℝ) := by exact_mod_cast h1
  have hp : 0 < (R:ℝ) := zero_lt_one.trans_le he
  have hh : (d:ℝ) * Real.log R + (n:ℝ) * Real.log (rate p) ≤ 0 := by
    linarith [mul_le_mul_of_nonneg_right hd (Real.log_nonneg he),
      mul_le_mul_of_nonpos_right hn hr.le]
  have he' := Real.exp_le_one_iff.mpr hh
  rwa [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp,
    Real.exp_log (rate_pos p)] at he'

private theorem many_prefactor {x L : ℝ} {ℓ n D : ℕ}
    (hM : 1 ≤ M) (hC : 0 < C) (hx : 1 ≤ x) (h₁ : 2*C+4 ≤ x)
    (h₂ : 2*L+2*C ≤ x) (h₃ : M ≤ x) (hL : 0 ≤ L)
    (hℓ : (ℓ:ℝ) ≤ C * Real.log x) (hD : (D:ℝ) ≤ C*x) :
    (2*(D:ℝ)+1)^(3*ℓ) * (((ℓ:ℝ)+2)*2*M^(2*ℓ)*rate p^n) *
      ((L + D) + (L + D) - 1) ≤ x^(8*ℓ+4) * rate p^n := by
  have h₀ := zero_le_one.trans hx
  have hr := rate_pos p
  have hm := zero_le_one.trans hM
  have hA : 2*(D:ℝ)+1 ≤ x^2 := by
    linarith [mul_le_mul_of_nonneg_right h₁ h₀]
  have hB : ((ℓ:ℝ)+2)*2 ≤ x^2 := by
    linarith [mul_le_mul_of_nonneg_right h₁ h₀,
      mul_le_mul_of_nonneg_left (Real.log_le_self h₀) hC.le]
  have hE : (L + D) + (L + D) - 1 ≤ x^2 := by
    linarith [mul_le_mul_of_nonneg_right h₂ h₀, mul_le_mul_of_nonneg_right hx hL]
  calc
    _ ≤ (2*(D:ℝ)+1)^(3*ℓ) * (((ℓ:ℝ)+2)*2*M^(2*ℓ)*rate p^n) * x^2 :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ ≤ (x^2)^(3*ℓ) * (x^2*x^(2*ℓ)*rate p^n) * x^2 := by gcongr
    _ = _ := by
      rw [← pow_mul, show 8*ℓ+4 = 2*(3*ℓ) + (2 + 2*ℓ) + 2 by omega,
        pow_add, pow_add, pow_add]
      ring

theorem many_small (hM : 1 ≤ M) (hC : 0 < C) (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, ∀ ℓ n D : ℕ,
      (ℓ:ℝ) ≤ C * Real.log R → c * (R:ℝ)^(1/4:ℝ) ≤ (n:ℝ) → (D:ℝ) ≤ C * R →
      (2*(D:ℝ)+1)^(3*ℓ) * (((ℓ:ℝ)+2)*2*M^(2*ℓ)*rate p^n) *
        (((1-rate p)⁻¹ + D) + ((1-rate p)⁻¹ + D) - 1) ≤ 1 := by
  let L := (1-rate p)⁻¹
  have hL : 0 ≤ L := inv_nonneg.mpr (sub_nonneg.mpr (rate_lt_one p).le)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have ha := absorb_logarithmic_power p (show 0 < 8*C+4 by positivity) hc
    (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [ha, ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (2*C+4),
    ht.eventually_ge_atTop (2*L+2*C), ht.eventually_ge_atTop M,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1] with R ha hx h₁ h₂ h₃ hg
  intro ℓ n D hℓ hn hD
  refine (many_prefactor p hM hC hx h₁ h₂ h₃ hL hℓ hD).trans (ha _ n ?_ hn)
  change 1 ≤ Real.log R at hg
  push_cast
  linarith

end Hubbard.Line.Many
