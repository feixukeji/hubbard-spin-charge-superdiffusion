module

public import Hubbard.CubicPairTerms
public import Hubbard.CubicScaleParameters
import Mathlib.Tactic.FieldSimp

/-!
# Three error estimates at an active width

For the two-site terms only the inverse square root of the width is
needed. The near-collision terms involve the square root of the ratio of
the discarded width to the full width. For Taylor remainders a whole
inverse width remains after counting offsets.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {R C ρ δ ℓ d M u : ℝ}

def pairScaleCost (p : Model) (C ρ δ : ℝ) :=
  pairTermsCost p * Real.sqrt 10 * (2*firstCost C ρ + ρ⁻¹) * Real.sqrt (2/δ)

def discardedScaleCost (p : Model) (C ρ δ : ℝ) :=
  tripleCost p * Real.sqrt 675 * (firstCost C ρ + ρ⁻¹) * Real.sqrt (2/δ)

def taylorScaleCost (p : Model) (C ρ δ : ℝ) :=
  tripleCost p * 10 * (secondCost C ρ + 4*(ρ⁻¹)^2) * Real.sqrt (2/δ)

theorem pairScaleCost_nonneg (p : Model) (hC : ShapeCost C) (hρ : 0 < ρ) (hδ : 0 < δ) :
    0 ≤ pairScaleCost p C ρ δ := by
  have := pairTermsCost_nonneg p
  have := hC.first_pos hρ
  have := div_nonneg (show (0:ℝ) ≤ 2 by norm_num) hδ.le
  unfold pairScaleCost
  positivity

theorem discardedScaleCost_nonneg (p : Model) (hC : ShapeCost C) (hρ : 0 < ρ)
    (hδ : 0 < δ) : 0 ≤ discardedScaleCost p C ρ δ := by
  have := tripleCost_nonneg p
  have := hC.first_pos hρ
  have := div_nonneg (show (0:ℝ) ≤ 2 by norm_num) hδ.le
  unfold discardedScaleCost
  positivity

theorem taylorScaleCost_nonneg (p : Model) (hC : ShapeCost C) (hρ : 0 < ρ)
    (hδ : 0 < δ) : 0 ≤ taylorScaleCost p C ρ δ := by
  have := tripleCost_nonneg p
  have := hC.second_pos hρ
  have := div_nonneg (show (0:ℝ) ≤ 2 by norm_num) hδ.le
  unfold taylorScaleCost
  positivity

private theorem first_width (hρ : 0 < ρ) (hℓ : 0 < ℓ) (hd : ℓ ≤ d) (hM : 0 ≤ M)
    (a b : ℝ) :
    a * (b * M / ℓ) + M / (ρ*d) ≤ (a*b + ρ⁻¹) * M / ℓ := by
  refine (add_le_add le_rfl
    (div_le_div_of_nonneg_left hM (mul_pos hρ hℓ) (mul_le_mul_of_nonneg_left hd hρ.le))).trans_eq ?_
  ring

private theorem second_width (hρ : 0 < ρ) (hℓ : 0 < ℓ) (hd : ℓ ≤ d) (hM : 0 ≤ M)
    (a : ℝ) :
    a * M / ℓ^2 + 4*M / (ρ*d)^2 ≤ (a + 4*(ρ⁻¹)^2) * M / ℓ^2 := by
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity)
    (pow_pos (mul_pos hρ hℓ) 2) (pow_le_pow_left₀ (mul_pos hρ hℓ).le
      (mul_le_mul_of_nonneg_left hd hρ.le) _))).trans_eq ?_
  ring

private theorem count_sqrt_width {A B L E : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hu : 0 ≤ u) (hℓ : 0 < ℓ)
    (he : Real.sqrt (u/ℓ) ≤ E) :
    A * Real.sqrt (B*u*ℓ) * (L*M/ℓ) ≤ A * Real.sqrt B * L * E * M := by
  have hs : Real.sqrt ℓ / ℓ = 1 / Real.sqrt ℓ := by
    rw [div_eq_div_iff hℓ.ne' (Real.sqrt_pos.mpr hℓ).ne',← sq,Real.sq_sqrt hℓ.le,one_mul]
  rw [Real.sqrt_mul (mul_nonneg hB hu),Real.sqrt_mul hB]
  calc
    _ = A * Real.sqrt B * L * (Real.sqrt u * (Real.sqrt ℓ/ℓ)) * M := by ring
    _ = A * Real.sqrt B * L * Real.sqrt (u/ℓ) * M := by
      rw [hs,Real.sqrt_div hu]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hM

theorem WidthBounds.pairTerms_scale (hw : WidthBounds δ d R ℓ u) (p : Model)
    (hC : ShapeCost C) (hρ : 0 < ρ) (hδ : 0 < δ) (hR : 1 ≤ R)
    (hact : R^(1/2:ℝ) < d) (hM : 0 ≤ M) :
    pairTermsCost p * Real.sqrt (10*ℓ) *
      (2 * (firstCost C ρ * M / ℓ) + M / (ρ*d)) ≤
      pairScaleCost p C ρ δ * R^(-1/8:ℝ) * M := by
  have hℓ := zero_lt_one.trans_le hw.one
  have hd : ℓ ≤ d := by linarith [hw.one,hw.upper]
  have hc := pairTermsCost_nonneg p
  have hf := hC.first_pos hρ
  refine (mul_le_mul_of_nonneg_left (first_width hρ hℓ hd hM 2 (firstCost C ρ))
    (by positivity)).trans ?_
  have hu : Real.sqrt (1/ℓ) ≤ Real.sqrt (2/δ) * R^(-1/8:ℝ) := by
    rw [Real.sqrt_div zero_le_one,Real.sqrt_one]
    exact inv_sqrt_width_bound hδ hR hact hw.lower
  have he := count_sqrt_width hc (show (0:ℝ) ≤ 10 by norm_num)
    (show 0 ≤ 2*firstCost C ρ + ρ⁻¹ by positivity) hM zero_le_one hℓ hu
  rw [mul_one] at he
  exact he.trans_eq (by unfold pairScaleCost; ring)

theorem WidthBounds.discarded_scale (hw : WidthBounds δ d R ℓ u) (p : Model)
    (hC : ShapeCost C) (hρ : 0 < ρ) (hδ : 0 < δ) (hR : 1 ≤ R)
    (hact : R^(1/2:ℝ) < d) (hM : 0 ≤ M) :
    tripleCost p * Real.sqrt (675*u*ℓ) * (firstCost C ρ * M / ℓ + M / (ρ*d)) ≤
      discardedScaleCost p C ρ δ * R^(-1/8:ℝ) * M := by
  have hℓ := zero_lt_one.trans_le hw.one
  have hd : ℓ ≤ d := by linarith [hw.one,hw.upper]
  have hc := tripleCost_nonneg p
  have hf := hC.first_pos hρ
  have hr := zero_le_one.trans hR
  have hu : 0 ≤ u := (Real.rpow_nonneg hr _).trans hw.retained
  have hh := first_width hρ hℓ hd hM 1 (firstCost C ρ)
  rw [one_mul,one_mul] at hh
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  exact (count_sqrt_width hc (by norm_num : (0:ℝ) ≤ 675)
    (show 0 ≤ firstCost C ρ + ρ⁻¹ by positivity) hM hu hℓ
    (sqrt_ratio_bound hδ hR hact hw.lower hw.small.le)).trans_eq
      (by unfold discardedScaleCost; ring)

theorem WidthBounds.taylor_scale (hw : WidthBounds δ d R ℓ u) (p : Model)
    (hC : ShapeCost C) (hρ : 0 < ρ) (hδ : 0 < δ) (hR : 1 ≤ R)
    (hact : R^(1/2:ℝ) < d) (hM : 0 ≤ M) :
    tripleCost p * (10*ℓ) * (secondCost C ρ * M / ℓ^2 + 4*M / (ρ*d)^2) ≤
      taylorScaleCost p C ρ δ * R^(-1/8:ℝ) * M := by
  have hℓ := zero_lt_one.trans_le hw.one
  have hd : ℓ ≤ d := by linarith [hw.one,hw.upper]
  have hc := tripleCost_nonneg p
  have hf := hC.second_pos hρ
  have hs : Real.sqrt ℓ ≤ ℓ := Real.sqrt_le_iff.mpr ⟨hℓ.le,by nlinarith [hw.one]⟩
  have he := (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hℓ) hs).trans
    (inv_sqrt_width_bound hδ hR hact hw.lower)
  refine (mul_le_mul_of_nonneg_left (second_width hρ hℓ hd hM (secondCost C ρ))
    (by positivity)).trans ?_
  calc
    _ = tripleCost p * 10 * (secondCost C ρ + 4*(ρ⁻¹)^2) * (1/ℓ) * M := by
      field_simp
    _ ≤ tripleCost p * 10 * (secondCost C ρ + 4*(ρ⁻¹)^2) *
        (Real.sqrt (2/δ) * R^(-1/8:ℝ)) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hM
    _ = _ := by unfold taylorScaleCost; ring

end Hubbard.Line.Cubic
