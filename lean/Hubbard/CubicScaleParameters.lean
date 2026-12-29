module

public import Hubbard.CubicNode
public import Hubbard.CubicLayerAverage
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scales at every active node

We choose the lower width fraction once, before taking the outer length
to infinity. Both discarded end scales and inverse square-root widths
then carry a uniform negative power of the outer length.
-/

@[expose] public section
noncomputable section
open Filter
namespace Hubbard.Line.Cubic

variable {K j : ℕ} {ε R ρ δ d ℓ u : ℝ}

structure ActiveScale (K : ℕ) (ε R ρ : ℝ) : Prop where
  one : 1 ≤ R
  log : 1 ≤ Real.log R
  threshold : 2 ≤ R^(1/4:ℝ)
  positive : 0 < ε
  small : ε ≤ 1/100
  minimum : ∀ x : Node R ρ, R^(1/2:ℝ) < x.d → R^(1/4:ℝ) ≤ fraction K ε*x.d
  radius : ∀ x : Node R ρ, R^(1/2:ℝ) < x.d → 1 ≤ ρ*x.d

structure WidthBounds (δ d R ℓ u : ℝ) : Prop where
  one : 1 ≤ ℓ
  lower : δ*d ≤ ℓ
  upper : ℓ ≤ d/100
  retained : R^(1/4:ℝ) ≤ u
  small : u < 2*R^(1/4:ℝ)

theorem eventually_activeScale (K : ℕ) (hε : 0 < ε) (he : ε ≤ 1/100) (hρ : 0 < ρ) :
    ∀ᶠ R : ℝ in atTop, ActiveScale K ε R ρ := by
  have hδ := fraction_pos K hε
  have ht := tendsto_rpow_atTop (show (0:ℝ) < 1/4 by norm_num)
  have ht' := tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 1,
    ht.eventually_ge_atTop 2, (ht.const_mul_atTop hδ).eventually_ge_atTop 1,
    (ht'.const_mul_atTop hρ).eventually_ge_atTop 1] with R hR hlog ha hmin hr
  have hp : 0 < R := by linarith
  refine ⟨hR,hlog,ha,hε,he,?_,?_⟩
  · intro x hx
    calc
      _ = 1 * R^(1/4:ℝ) := by rw [one_mul]
      _ ≤ fraction K ε * R^(1/4:ℝ) * R^(1/4:ℝ) :=
        mul_le_mul_of_nonneg_right hmin (by positivity)
      _ = fraction K ε * R^(1/2:ℝ) := by
        rw [mul_assoc,← Real.rpow_add hp]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hx.le hδ.le
  · intro x hx
    exact le_trans hr (mul_le_mul_of_nonneg_left hx.le hρ.le)

theorem ActiveScale.width_bounds (hr : ActiveScale K ε R ρ)
    (x : Node R ρ) (hact : R^(1/2:ℝ) < x.d) (hj : j < K) :
    WidthBounds (fraction K ε) x.d R (width K ε x.d j)
      (retainedScale (R^(1/4:ℝ)) (width K ε x.d j)) := by
  have hl := width_lower K hr.positive.le x.geo.pos.le j
  have hw := (hr.minimum x hact).trans hl
  have hn := retainedScale_bounds (by linarith [hr.threshold] : 0 < R^(1/4:ℝ)) hw
  have hu := (width_upper hr.positive.le x.geo.pos.le hj).trans
    (mul_le_mul_of_nonneg_right hr.small x.geo.pos.le)
  exact ⟨by linarith [hr.threshold],hl,by linarith,hn.1,hn.2⟩

theorem sqrt_ratio_bound (hδ : 0 < δ) (hR : 1 ≤ R) (hact : R^(1/2:ℝ) < d)
    (hl : δ*d ≤ ℓ) (hu : u ≤ 2*R^(1/4:ℝ)) :
    Real.sqrt (u/ℓ) ≤ Real.sqrt (2/δ) * R^(-1/8:ℝ) := by
  have hp : 0 < R := by linarith
  have hw := (mul_le_mul_of_nonneg_left hact.le hδ.le).trans hl
  have hw' : 0 < ℓ := lt_of_lt_of_le (by positivity) hw
  calc
    _ ≤ Real.sqrt ((2*R^(1/4:ℝ))/(δ*R^(1/2:ℝ))) := by
      apply Real.sqrt_le_sqrt
      exact (div_le_div_of_nonneg_right hu hw'.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hw)
    _ = _ := by
      rw [show (2*R^(1/4:ℝ))/(δ*R^(1/2:ℝ)) = 2/δ*(R^(1/4:ℝ)/R^(1/2:ℝ)) by ring,
        ← Real.rpow_sub hp,Real.sqrt_mul (by positivity : 0 ≤ 2/δ),
        Real.sqrt_eq_rpow (R^((1:ℝ)/4-1/2)),← Real.rpow_mul hp.le]
      norm_num

theorem inv_sqrt_width_bound (hδ : 0 < δ) (hR : 1 ≤ R) (hact : R^(1/2:ℝ) < d)
    (hl : δ*d ≤ ℓ) :
    1/Real.sqrt ℓ ≤ Real.sqrt (2/δ) * R^(-1/8:ℝ) := by
  have ha := Real.one_le_rpow hR (show (0:ℝ) ≤ 1/4 by norm_num)
  simpa only [Real.sqrt_div (show (0:ℝ) ≤ 1 by norm_num),Real.sqrt_one] using
    sqrt_ratio_bound hδ hR hact hl (show 1 ≤ 2*R^(1/4:ℝ) by linarith)

end Hubbard.Line.Cubic
