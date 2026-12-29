module

public import Hubbard.Main
public import Hubbard.LineTriangular
public import Hubbard.LineLowFrequency

/-!
# Observable consequences on the symmetry lines

All profiles in this file are defined by matrix thermodynamic limits.
The average, the lower bound valid at each time, and the low-frequency
limits are stated separately.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
namespace Hubbard
open Line

/-- The field conjugate to the measured density vanishes. -/
def SymmetryLine (p : Model) : Channel → Prop
  | .spin => p.h = 0
  | .charge => p.μ = 0

variable {p : Model} {q : Channel} {a : ℝ}

theorem SymmetryLine.density_sum (hf : SymmetryLine p q) (t : ℝ) :
    HasSum (fun x : ℤ => lineCorr p q x t) (susceptibility p q : ℂ) := by
  cases q with
  | spin => exact spin_lineCorr_sum p hf t
  | charge => exact charge_lineCorr_sum p hf t

theorem SymmetryLine.transport (hf : SymmetryLine p q) (hβ : 0 < p.β)
    (hU : p.U ≠ 0) (ha : a ≠ 0) : ChannelConclusions p q a := by
  cases q with
  | spin => exact spin_transport p hβ hf hU ha
  | charge => exact charge_transport p hβ hf hU ha

namespace ChannelConclusions

variable (h : ChannelConclusions p q a)
include h

theorem linear_lower : ∃ c > (0:ℝ), ∀ᶠ t : ℝ in atTop, c*t ≤ tD (lineDiffusion p q) t := by
  obtain ⟨c,hc,_,_,_,_,hx⟩ := h.criterion.test
  refine ⟨c,hc,?_⟩
  filter_upwards [hx,eventually_ge_atTop (0:ℝ)] with t ht ht'
  rw [tD,mul_comm c]
  exact mul_le_mul_of_nonneg_left ht.1 ht'

theorem two_sided : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ γ > (0:ℝ), ∀ᶠ t : ℝ in atTop,
    c*t ≤ lineMoment p q 2 t ∧ lineMoment p q 2 t ≤ C*t^(2-γ) := by
  obtain ⟨c,hc,hl⟩ := h.linear_lower
  obtain ⟨γ,hγ,C,hu⟩ := h.subballistic
  refine ⟨c,hc,max 1 C,zero_lt_one.trans_le (le_max_left ..),γ,hγ,?_⟩
  filter_upwards [hl,eventually_ge_atTop (1:ℝ)] with t ht ht'
  rw [secondMoment_eq]
  exact ⟨ht,(hu t ht').trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (Real.rpow_nonneg (zero_le_one.trans ht') _))⟩

theorem vanishing_ballistic :
    Tendsto (fun t : ℝ => lineMoment p q 2 t / t^2) atTop (𝓝 0) := by
  let := (currentBochner p q).finite
  have hlim := ballistic_limit (currentBochner p q).measure
  rw [measureReal_def,h.no_drude_atom,ENNReal.toReal_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  obtain ⟨he,hf,hg⟩ := green_kubo_full p q t ht
  rw [secondMoment_eq,he,hf,hg]
  rfl

theorem response_eq_regular (hβ : 0 < p.β) {ε : ℝ} (hε : 0 < ε) :
    kuboResponse p q a ε 0 = regularConductivity p.β a (currentBochner p q).measure ε := by
  rw [kuboResponse_zero p q hβ a hε,measureReal_def,h.no_drude_atom,ENNReal.toReal_zero,
    mul_zero,zero_div,add_zero]

theorem mass_lower (hβ : 0 < p.β) (C δ : ℝ) (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ C*r <
      (regularConductivityMeasure p.β a (currentBochner p q).measure).real (Set.Icc (-r) r) := by
  let := (currentBochner p q).finite
  exact regularConductivity_mass_lower hβ h.conductivity_lower C δ hδ

theorem no_finite_density (hβ : 0 < p.β) (f : ℝ → ℝ) (l : ℝ)
    (hf : Tendsto f (𝓝[≠] (0 : ℝ)) (𝓝 l)) :
    ¬ ∀ᶠ r in 𝓝[>] (0 : ℝ), (regularConductivityMeasure p.β a
      (currentBochner p q).measure).real (Set.Icc (-r) r) = ∫ x in Set.Icc (-r) r, f x := by
  let := (currentBochner p q).finite
  exact regularConductivity_no_finite_density hβ h.conductivity_lower f l hf

theorem unweighted_no_limit (hβ : 0 < p.β) :
    ¬ ∃ l : ℝ, Tendsto (unweightedDuhamel p q) atTop (𝓝 l) :=
  Line.unweighted_no_limit p q hβ h.criterion

theorem average_divergence :
    Tendsto (fun T : ℝ => 1/T * ∫ t in T..(2*T), lineDiffusion p q t) atTop atTop :=
  dyadic_diffusion_tendsto p q h.criterion

end ChannelConclusions

/-- Neither the time-domain estimate nor the Drude result needs a probe parameter. -/
theorem SymmetryLine.dynamics (hf : SymmetryLine p q) (hβ : 0 < p.β) (hU : p.U ≠ 0) :
    (∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ γ > (0:ℝ), ∀ᶠ t : ℝ in atTop,
      c*t ≤ lineMoment p q 2 t ∧ lineMoment p q 2 t ≤ C*t^(2-γ)) ∧
    (currentBochner p q).measure {0} = 0 ∧
    Tendsto (fun t : ℝ => lineMoment p q 2 t / t^2) atTop (𝓝 0) ∧
    PowerBounds (lineDiffusion p q) ∧
    Tendsto (fun T : ℝ => 1/T * ∫ t in T..(2*T), lineDiffusion p q t) atTop atTop := by
  have h := hf.transport hβ hU (one_ne_zero : (1:ℝ) ≠ 0)
  exact ⟨h.two_sided,h.no_drude_atom,h.vanishing_ballistic,h.power_bounds,h.average_divergence⟩

end Hubbard
