module

public import Hubbard.InfiniteVolume
public import Hubbard.LineCutIncrement
public import Hubbard.CubicControl
public import Hubbard.ScaleRecursion
public import Hubbard.AbelConductivity
public import Hubbard.Gaps
public import Hubbard.Sequence

/-!
# From the infinite Hubbard chain to transport

The model determines the state, the dynamics, the current trajectory, the
spectral measure, the static response and the Kubo conductivity. Theorems
about these objects can be used independently of long-time estimates.
-/

@[expose] public section

open Filter MeasureTheory Topology
namespace Hubbard

/-- The averaged, exceptional-set and limsup conclusions of Theorem 1.1.
No pointwise large-time lower or upper bound is included. -/
structure PowerBounds (D : ℝ → ℝ) : Prop where
  averages : ∃ c > (0 : ℝ), ∀ᶠ T in atTop,
      c * T ^ (6/5 : ℝ) ≤ 1 / T * (∫ t in (0 : ℝ)..T, tD D t) ∧
      1 / T * (∫ t in (0 : ℝ)..T, tD D t) ≤ Estar D T ∧
      c * T ^ (1/4 : ℝ) ≤ Dstar D T ∧
      c * T ^ (1/5 : ℝ) ≤ 1 / T * (∫ t in T..(2*T), D t)
  exceptional : ∀ ε : ℝ, 0 < ε → ε < 1/5 → ∃ C > (0:ℝ), ∀ᶠ T in atTop,
    volume (Bad D ε ∩ Set.Icc 0 T) ≤ ENNReal.ofReal (C * T ^ (3/4 + 5/4 * ε))
  exponent : ((2 - Real.sqrt 3 : ℝ) : EReal) ≤
    limsup (fun t : ℝ => ((Real.log (D t) / Real.log t : ℝ) : EReal)) atTop

theorem Criterion.powerBounds {D : ℝ → ℝ} (h : Criterion D) : PowerBounds D :=
  ⟨h.averages, fun _ hε _ => h.products.bad_measure hε, h.limsup_exponent⟩

/-- A single spin-channel input at (-U, h, 0) also gives the charge profile
at (U, 0, h), with identical time dependence and constants. -/
theorem spin_charge_of_current_tests {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {j : ℝ → V} {β U h : ℝ}
    (hs : HasProfile .spin β (-U) h 0 (diffusion j)) (hj : Orbit j) (ht : CurrentTests j) :
    ∃ D, HasProfile .spin β (-U) h 0 D ∧ HasProfile .charge β U 0 h D ∧ PowerBounds D := by
  refine ⟨diffusion j, hs, ?_, (hj.criterion ht).powerBounds⟩
  simpa only [neg_neg] using profile_shiba.mp hs

noncomputable section

def spinModel (β U h : ℝ) : Line.Model := ⟨β, -U, h, 0⟩

def chargeModel (β U h : ℝ) : Line.Model := ⟨β, U, 0, h⟩

variable {β U h : ℝ}

@[simp] theorem spinModel_shiba (β U h : ℝ) :
    (spinModel β U h).shiba = chargeModel β U h := by
  simp [Line.Model.shiba, spinModel, chargeModel]

/-- Both infinite-volume systems, including KMS uniqueness, the identification
of the second moment, and equality of the physical spectral measures. -/
theorem infinite_chains (hβ : 0 < β) (U h : ℝ) :
    Line.InfiniteVolumeFacts (spinModel β U h) .spin ∧
    Line.InfiniteVolumeFacts (chargeModel β U h) .charge ∧
    Line.lineDiffusion (spinModel β U h) .spin = Line.lineDiffusion (chargeModel β U h) .charge ∧
    (Line.currentBochner (spinModel β U h) .spin).measure =
      (Line.currentBochner (chargeModel β U h) .charge).measure ∧
    ∀ a, Line.thermalSusceptibility (spinModel β U h) .spin a =
      Line.thermalSusceptibility (chargeModel β U h) .charge a := by
  refine ⟨Line.infiniteVolume _ _ hβ, Line.infiniteVolume _ _ hβ, ?_, ?_, ?_⟩
  · rw [← spinModel_shiba]
    exact Line.lineDiffusion_shiba _
  · rw [← spinModel_shiba]
    exact Line.currentBochner_shiba _
  · intro a
    rw [← spinModel_shiba]
    exact Line.thermalSusceptibility_shiba _ _

/-- Section 4 and the broadened, full Kubo response, independently of
the zero-frequency atom. -/
structure InfiniteLowerBounds (p : Line.Model) (q : Channel) : Prop where
  thermal : Line.InfiniteVolumeFacts p q
  criterion : Criterion (Line.lineDiffusion p q)
  power : PowerBounds (Line.lineDiffusion p q)
  response : ∀ a : ℝ, a ≠ 0 → ∃ c > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    c * ε ^ (-(1/5 : ℝ)) ≤ Line.kuboResponse p q a ε 0
  divergence : ∀ a : ℝ, a ≠ 0 → Tendsto (fun ε =>
    Line.kuboResponse p q a ε 0 / Line.thermalSusceptibility p q a) (𝓝[>] (0:ℝ)) atTop

theorem infiniteLowerBounds_of_criterion (p : Line.Model) (q : Channel) (hβ : 0 < p.β)
    (hc : Criterion (Line.lineDiffusion p q)) : InfiniteLowerBounds p q := by
  have he (a : ℝ) : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      |Line.kuboResponse p q a ε 0 - p.β * a^2 / 2 * abel (Line.lineDiffusion p q) ε| ≤
        kuboErrorConstant p.β a (Line.currentBochner p q).measure * ε :=
    (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ hε =>
      Line.kuboResponse_error p q hβ a hε
  refine ⟨Line.infiniteVolume p q hβ,hc,hc.powerBounds,fun a ha => ?_,fun a ha => ?_⟩
  · exact hc.conductivity (fun ε => Line.kuboResponse p q a ε 0) hβ ha
      (kuboErrorConstant_nonneg hβ _ _) (he a)
  · exact hc.einstein (fun ε => Line.kuboResponse p q a ε 0) hβ ha
      (kuboErrorConstant_nonneg hβ _ _) (Line.thermalSusceptibility_pos p q hβ ha) (he a)

/-- No microscopic, thermodynamic or long-time estimates are assumed. -/
theorem spin_lower (p : Line.Model) (hβ : 0 < p.β) (hf : p.h = 0) (hU : p.U ≠ 0) :
    InfiniteLowerBounds p .spin :=
  infiniteLowerBounds_of_criterion p .spin hβ (Line.line_criterion p hβ.le hf hU)

theorem charge_lower (p : Line.Model) (hβ : 0 < p.β) (hμ : p.μ = 0) (hU : p.U ≠ 0) :
    InfiniteLowerBounds p .charge := by
  have hc := Line.line_criterion p.shiba hβ.le hμ (neg_ne_zero.mpr hU)
  have he : Line.lineDiffusion p.shiba .spin = Line.lineDiffusion p .charge := by
    simpa only [Line.Model.shiba_shiba] using
      (show Line.lineDiffusion p.shiba .spin = Line.lineDiffusion p.shiba.shiba .charge from
        Line.lineDiffusion_shiba _)
  exact infiniteLowerBounds_of_criterion p .charge hβ (he ▸ hc)

theorem hubbard_lower_bounds (hβ : 0 < β) (hU : U ≠ 0) (h : ℝ) :
    InfiniteLowerBounds (spinModel β U h) .spin ∧
    InfiniteLowerBounds (chargeModel β U h) .charge :=
  ⟨spin_lower _ hβ rfl (neg_ne_zero.mpr hU),charge_lower _ hβ rfl hU⟩

def Line.CubicControl.section5 {p : Line.Model} (hc : Line.CubicControl p) :
    Section5Input (Line.lineCurrent p .spin) :=
  Section5Input.of_cubic_steps (Line.yangianFlow p) hc.choose_spec.1 hc.choose_spec.2.1
    hc.choose_spec.2.2.choose_spec.1 hc.choose_spec.2.2.choose_spec.2

/-- Physical parameters. All state, spectral, current-test and iteration
estimates used below are derived from the model. -/
structure PaperInputs (β U h : ℝ) where
  beta_pos : 0 < β
  U_ne_zero : U ≠ 0
  a : ℝ
  a_ne_zero : a ≠ 0

namespace PaperInputs

variable (data : PaperInputs β U h)

def j (_data : PaperInputs β U h) := Line.lineCurrent (spinModel β U h) .spin

def σ := regularConductivity β data.a (Line.currentBochner (spinModel β U h) .spin).measure

def χ := Line.thermalSusceptibility (spinModel β U h) .spin data.a

def K := kuboErrorConstant β data.a (Line.currentBochner (spinModel β U h) .spin).measure

def thermal_limit : InfiniteThermalProfile .spin β (-U) h 0 (diffusion data.j) :=
  Line.currentThermal (spinModel β U h) .spin

theorem spin_profile : HasProfile .spin β (-U) h 0 (diffusion data.j) :=
  data.thermal_limit.hasProfile

theorem local_limit :
    LocalCorrelationLimit .spin β (-U) h 0 data.thermal_limit.input.C :=
  data.thermal_limit.input.local_limit

theorem clustering : WindowClustering data.thermal_limit.input.C :=
  data.thermal_limit.input.clustering

def microscopic : MicroscopicCurrentVectorInput data.j :=
  Line.yangianVectors (spinModel β U h) data.beta_pos.le rfl (neg_ne_zero.mpr data.U_ne_zero)

theorem tests : CurrentTests data.j := data.microscopic.toCurrentTests

theorem orbit : Orbit data.j := Line.lineCurrent_orbit _ _

def spectral_input : OrbitSpectralRepresentation data.j := Line.currentSpectral _ _

def spectral : SpectralRepresentation (diffusion data.j) := data.spectral_input.toDrude

def correlation_spectral : CorrelationSpectralRepresentation (correlation data.j) :=
  data.spectral_input.spectral

include data in
theorem cubic : Line.CubicControl (spinModel β U h) :=
  Line.cubic_control _ rfl (neg_ne_zero.mpr data.U_ne_zero)

def section5 : Section5Input data.j := data.cubic.section5

theorem section5_upper :
    0 < Section5Input.gamma data.section5.expansion.κ ∧
      ∀ᶠ t : ℝ in atTop, tD (diffusion data.j) t ≤
        16 * data.section5.expansion.C ^ 2 *
          t ^ (2 - Section5Input.gamma data.section5.expansion.κ) :=
  ⟨Section5Input.gamma_pos data.section5.expansion.κ_pos, data.section5.power_upper⟩

theorem K_nonneg : 0 ≤ data.K :=
  kuboErrorConstant_nonneg data.beta_pos _ _

theorem susceptibility_pos : 0 < data.χ :=
  Line.thermalSusceptibility_pos _ _ data.beta_pos data.a_ne_zero

theorem kubo_error : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    |data.σ ε - β * data.a ^ 2 / 2 * abel (diffusion data.j) ε| ≤ data.K * ε :=
  data.spectral_input.regular_kubo_error data.section5 data.beta_pos data.a

theorem spin_identification : diffusion data.j = Line.lineDiffusion (spinModel β U h) .spin :=
  Line.lineCurrent_diffusion _ _

theorem charge_identification : diffusion data.j = Line.lineDiffusion (chargeModel β U h) .charge :=
  data.spin_identification.trans (infinite_chains data.beta_pos U h).2.2.1

end PaperInputs

/-- Conclusions in either channel, expressed in terms of the infinite-chain
observables, with the same normalisation of the physical probe. -/
structure ChannelConclusions (p : Line.Model) (q : Channel) (a : ℝ) : Prop where
  thermal : Line.InfiniteVolumeFacts p q
  criterion : Criterion (Line.lineDiffusion p q)
  power_bounds : PowerBounds (Line.lineDiffusion p q)
  subballistic : ∃ γ > (0:ℝ), ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    tD (Line.lineDiffusion p q) t ≤ C * t ^ (2 - γ)
  no_drude_atom : (Line.currentBochner p q).measure {0} = 0
  conductivity_lower : ∃ c > (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    c * ε ^ (-(1 / 5 : ℝ)) ≤ regularConductivity p.β a (Line.currentBochner p q).measure ε
  einstein_divergence : Tendsto (fun ε : ℝ =>
    regularConductivity p.β a (Line.currentBochner p q).measure ε /
      Line.thermalSusceptibility p q a) (𝓝[>] (0 : ℝ)) atTop

theorem ChannelConclusions.shiba {p : Line.Model} {a : ℝ}
    (hβ : 0 < p.β) (hs : ChannelConclusions p .spin a) :
    ChannelConclusions p.shiba .charge a := by
  have he : Line.lineDiffusion p .spin = Line.lineDiffusion p.shiba .charge :=
    Line.lineDiffusion_shiba p
  refine ⟨Line.infiniteVolume _ _ hβ, he ▸ hs.criterion, he ▸ hs.power_bounds, ?_, ?_, ?_, ?_⟩
  · rw [← he]
    exact hs.subballistic
  · rw [← Line.currentBochner_shiba]
    exact hs.no_drude_atom
  · rw [← Line.currentBochner_shiba, Line.Model.shiba_beta]
    exact hs.conductivity_lower
  · simp only [← Line.currentBochner_shiba, ← Line.thermalSusceptibility_shiba,
      Line.Model.shiba_beta]
    exact hs.einstein_divergence

structure PaperConclusions (data : PaperInputs β U h) : Prop where
  spin : ChannelConclusions (spinModel β U h) .spin data.a
  charge : ChannelConclusions (chargeModel β U h) .charge data.a
  same_profile : Line.lineDiffusion (spinModel β U h) .spin =
    Line.lineDiffusion (chargeModel β U h) .charge

theorem paper_conclusions (data : PaperInputs β U h) : PaperConclusions data := by
  have criterion := data.orbit.criterion data.tests
  have hupper := data.section5_upper
  have hs : ChannelConclusions (spinModel β U h) .spin data.a := by
    refine ⟨Line.infiniteVolume _ _ data.beta_pos, ?_, ?_, ?_,
      data.spectral.no_drude_atom hupper.1 hupper.2,
      criterion.conductivity data.σ data.beta_pos data.a_ne_zero data.K_nonneg data.kubo_error,
      criterion.einstein data.σ data.beta_pos data.a_ne_zero data.K_nonneg
        data.susceptibility_pos data.kubo_error⟩
    · rw [← data.spin_identification]
      exact criterion
    · rw [← data.spin_identification]
      exact criterion.powerBounds
    · rw [← data.spin_identification]
      exact ⟨_, hupper.1, _, fun _ ht => data.section5.power_upper_at ht⟩
  exact ⟨hs, by simpa only [spinModel_shiba] using hs.shiba data.beta_pos,
    data.spin_identification.symm.trans data.charge_identification⟩

/-- Two-channel conclusions with all physical parameters exposed. -/
theorem hubbard_transport (hβ : 0 < β) (hU : U ≠ 0) (h : ℝ) {a : ℝ} (ha : a ≠ 0) :
    ChannelConclusions (spinModel β U h) .spin a ∧
    ChannelConclusions (chargeModel β U h) .charge a := by
  have H := paper_conclusions (β := β) (U := U) (h := h) ⟨hβ,hU,a,ha⟩
  exact ⟨H.spin,H.charge⟩

theorem spin_transport (p : Line.Model) (hβ : 0 < p.β) (hf : p.h = 0)
    (hU : p.U ≠ 0) {a : ℝ} (ha : a ≠ 0) : ChannelConclusions p .spin a := by
  have he : spinModel p.β (-p.U) p.μ = p := by simp [spinModel, ← hf]
  exact he ▸ (hubbard_transport hβ (neg_ne_zero.mpr hU) p.μ ha).1

theorem charge_transport (p : Line.Model) (hβ : 0 < p.β) (hμ : p.μ = 0)
    (hU : p.U ≠ 0) {a : ℝ} (ha : a ≠ 0) : ChannelConclusions p .charge a := by
  have he : chargeModel p.β p.U p.h = p := by simp [chargeModel, ← hμ]
  exact he ▸ (hubbard_transport hβ hU p.h ha).2

end
end Hubbard
