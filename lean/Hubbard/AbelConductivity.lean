module

public import Hubbard.AbelKernel
public import Hubbard.DuhamelMeasure
public import Hubbard.Subballistic

/-!
# Regular conductivity and the Abel error

We integrate the Lorentz kernel against the Duhamel spectral measure
restricted to nonzero frequencies. We exhibit the missing pole for arbitrary
spectra before using the Section 5 bound to show it vanishes.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace Hubbard

theorem lorentz_gBeta_error {ε : ℝ} (hε : 0 < ε) (β ω : ℝ) :
    0 ≤ lorentz ε ω * (1 - gBeta β ω) ∧
    lorentz ε ω * (1 - gBeta β ω) ≤ ε * β^2 / 4 := by
  have hl := (lorentz_bounds hε ω).1.le
  refine ⟨mul_nonneg hl (sub_nonneg.mpr (gBeta_bounds β ω).2), ?_⟩
  apply (mul_le_mul_of_nonneg_left (gBeta_quadratic β ω) hl).trans
  rw [lorentz, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [show 0 ≤ ε^3 * β^2 by positivity]

/-- The factor π in the conductivity measure cancels the 1/π of the Lorentz kernel. -/
def regularConductivity (β a : ℝ) (ν : Measure ℝ) (ε : ℝ) : ℝ :=
  β * a^2 * ∫ ω in ({0} : Set ℝ)ᶜ, lorentz ε ω ∂duhamelMeasure β ν

/-- Explicit coefficient of the O(ε) error in Section 6.1. -/
def kuboErrorConstant (β a : ℝ) (ν : Measure ℝ) : ℝ :=
  β * a^2 * β^2 / 4 * ν.real Set.univ

theorem kuboErrorConstant_nonneg {β : ℝ} (hβ : 0 < β) (a : ℝ) (ν : Measure ℝ) :
    0 ≤ kuboErrorConstant β a ν :=
  mul_nonneg (by positivity) measureReal_nonneg

/-- Removing the zero mode subtracts exactly the Drude pole. -/
theorem regularConductivity_add_pole (β a : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {ε : ℝ} (hε : 0 < ε) :
    regularConductivity β a ν ε + β * a^2 * ν.real {0} / ε =
      β * a^2 * ∫ ω, lorentz ε ω ∂duhamelMeasure β ν := by
  have hs : lorentz ε 0 = 1 / ε := by
    simp only [lorentz, zero_pow (by decide : 2 ≠ 0), add_zero]
    field_simp
  rw [regularConductivity, ← integral_add_compl (measurableSet_singleton 0)
    (integrable_lorentz hε (duhamelMeasure β ν)), integral_singleton, smul_eq_mul,
    measureReal_def, measureReal_def, duhamelMeasure_zero, hs]
  ring

namespace SpectralRepresentation

variable {D : ℝ → ℝ} (h : SpectralRepresentation D)

/-- Error estimate including the Drude pole, valid even with zero-frequency mass. -/
theorem kubo_error_with_pole {β ε : ℝ} (hβ : 0 < β) (a : ℝ) (hε : 0 < ε) :
    |regularConductivity β a h.measure ε + β * a^2 * h.measure.real {0} / ε -
      β * a^2 / 2 * abel D ε| ≤ kuboErrorConstant β a h.measure * ε := by
  let := h.finite
  rw [regularConductivity_add_pole β a h.measure hε, h.abel_eq hε]
  obtain ⟨h₀, h₁⟩ := compare_duhamel β (integrable_lorentz hε h.measure)
    (lorentz_gBeta_error hε β)
  have hp : 0 ≤ β * a^2 := by positivity
  rw [abs_of_nonpos (by linarith [mul_nonneg hp h₀])]
  unfold kuboErrorConstant
  linarith [mul_le_mul_of_nonneg_left h₁ hp]

theorem kubo_error_of_no_atom {β ε : ℝ} (hβ : 0 < β) (a : ℝ)
    (h₀ : h.measure {0} = 0) (hε : 0 < ε) :
    |regularConductivity β a h.measure ε - β * a^2 / 2 * abel D ε| ≤
      kuboErrorConstant β a h.measure * ε := by
  simpa only [measureReal_def, h₀, ENNReal.toReal_zero, mul_zero, zero_div, add_zero] using
    h.kubo_error_with_pole hβ a hε

/-- Section 5 eliminates the pole, giving precisely the error used by the
conductivity lower bound. -/
theorem regular_kubo_error {β : ℝ} (hβ : 0 < β) (a : ℝ) {C γ : ℝ} (hγ : 0 < γ)
    (hupper : ∀ᶠ t : ℝ in atTop, tD D t ≤ C * t ^ (2 - γ)) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), |regularConductivity β a h.measure ε - β * a^2 / 2 * abel D ε| ≤
      kuboErrorConstant β a h.measure * ε := by
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact h.kubo_error_of_no_atom hβ a (h.no_drude_atom hγ hupper) hε

end SpectralRepresentation

/-- For an orbit the two existing inputs suffice to discharge the Kubo
error field of the paper's transport theorem. -/
theorem OrbitSpectralRepresentation.regular_kubo_error
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {j : ℝ → V} (h : OrbitSpectralRepresentation j) (s : Section5Input j)
    {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ),
      |regularConductivity β a h.spectral.measure ε - β * a^2 / 2 * abel (diffusion j) ε| ≤
        kuboErrorConstant β a h.spectral.measure * ε :=
  h.toDrude.regular_kubo_error hβ a (Section5Input.gamma_pos s.expansion.κ_pos) s.power_upper

end Hubbard
