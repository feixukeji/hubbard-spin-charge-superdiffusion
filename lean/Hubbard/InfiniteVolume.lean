module

public import Hubbard.LineUniqueness
public import Hubbard.LineModeContinuity
public import Hubbard.LineFieldDerivative
public import Hubbard.LineMomentLimit
public import Hubbard.LineTotalCorrelation
public import Hubbard.LineDuhamelLimit
public import Hubbard.LineShibaCurrent
public import Hubbard.RingDuhamel
public import Hubbard.LineErgodicity
public import Hubbard.LineExhaustionKMS
public import Hubbard.LineLengthDynamics
public import Hubbard.LinePhysicalKMS

/-!
# Infinite-volume Hubbard theory

This entry point takes the Hamiltonian parameters and a channel. Positive
inverse temperature is needed for the KMS characterization and the
imaginary-time identities. There are no transport or test-vector hypotheses.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped ComplexOrder
namespace Hubbard.Line

variable (p : Model) (q : Channel)

theorem susceptibility_shiba :
    susceptibility p .spin = susceptibility p.shiba .charge := by
  rw [← (susceptibility_sum p .spin).tsum_eq, ← (susceptibility_sum p.shiba .charge).tsum_eq]
  apply tsum_congr
  intro x
  simp only [chainCov, ← state_shiba p, map_mul, shibaEquiv_spin_density]

theorem thermalSusceptibility_shiba (a : ℝ) :
    thermalSusceptibility p .spin a = thermalSusceptibility p.shiba .charge a := by
  rw [thermalSusceptibility, thermalSusceptibility, Model.shiba_beta, susceptibility_shiba]

theorem lengthDuhamel_spectral (hβ : 0 < p.β) (periodic : Bool) (t : ℝ) :
    HasSum (fun x : ℤ => limUnder atTop (fun L =>
      (lengthDuhamel p periodic (currentAt q x) (currentAt q 0) t L).re))
      (cosineCorrelation (duhamelMeasure p.β (currentBochner p q).measure) t) := by
  refine (matrixDuhamel_spectral p q hβ t).congr_fun fun x => ?_
  have h₁ := (currentAt_local q x).lengthDuhamel_limit p periodic (currentAt_local q 0) t
  have h₂ := (currentAt_local q x).quasi.duhamel_limit p hβ (currentAt_local q 0).quasi t
  exact ((Complex.continuous_re.continuousAt.tendsto.comp h₁).limUnder_eq).trans
    ((Complex.continuous_re.continuousAt.tendsto.comp h₂).limUnder_eq).symm

theorem physical_secondMoment (t : ℝ) :
    Tendsto (fun n => finiteMoment p q 2 n t) atTop
      (𝓝 (‖integrated (lineCurrent p q) t‖ ^ 2)) := by
  rw [integrated_norm_sq]
  exact secondMoment_limit p q t

/-- Existence and uniqueness of the ordinary even spectral measure.
The same measure controls the second moment and Duhamel response. -/
theorem unique_current_measure :
    ∃! ν : Measure ℝ, IsFiniteMeasure ν ∧ ν.map ((-1 : ℝ) * ·) = ν ∧
      (∀ t, totalCorr p q t = cosineCorrelation ν t) ∧
      ∀ t : ℝ, 0 ≤ t → tD (lineDiffusion p q) t = ∫ ω, kernel t ω ∂ν := by
  refine ⟨(currentBochner p q).measure,
    ⟨(currentBochner p q).finite, currentBochner_even p q,
     (currentBochner p q).correlation_representation, fun t ht => ?_⟩, ?_⟩
  · obtain ⟨h₁,h₂,h₃⟩ := green_kubo_full p q t ht
    exact h₁.trans (h₂.trans h₃)
  · rintro ν ⟨hν,he,hc,_⟩
    exact currentSpectral_unique p q he (by rw [lineCurrent_correlation]; exact hc)

/-- A single statement of the facts used to pass from the finite
Hamiltonians to the actual density and current on the line. -/
structure InfiniteVolumeFacts : Prop where
  normalized : state p 1 = 1
  positive : ∀ A, 0 ≤ state p (star A * A)
  faithful : ∀ A, state p (star A * A) = 0 ↔ A = 0
  mixing : ∀ A B, Tendsto (fun x => state p (A * translate x B)) cofinite
    (𝓝 (state p A * state p B))
  invariant : ∀ A, (∀ x, translate x A = A) ↔ A = state p A • (1 : ChainAlg)
  kms : IsKMSState p (state p)
  unique : ∀ φ, IsKMSState p φ → φ = state p
  expectation : ∀ {X : Family} (hx : Quasi X),
    Tendsto (finite p X) atTop (𝓝 (state p (ofQuasi hx)))
  dynamics : ∀ (periodic : Bool) {X Y : Family}, Local X → Local Y →
    TendstoLocallyUniformly (lengthCorrelation p periodic X Y) (correlation p X Y) atTop
  realization : ∀ A, Represents (physicalRead A) A
  physicalState : ∀ (periodic : Bool) {A : ChainAlg} {X : (L : ℕ) → Chain.Space L},
    Represents X A → Tendsto (fun L => Thermal.gibbs p.β (lengthH p periodic L) (X L))
      atTop (𝓝 (state p A))
  physicalFlow : ∀ (periodic : Bool) {A : ChainAlg} {X : (L : ℕ) → Chain.Space L},
    Represents X A → ∀ T : ℝ, TendstoUniformlyOn
      (fun L t => lengthEmbed L (Thermal.evolve t (lengthH p periodic L) (X L)))
      (fun t => flow p t A) atTop (Set.Icc (-T) T)
  strip : ∀ periodic A B, TendstoLocallyUniformlyOn
    (lengthCorrelation p periodic (realize A) (realize B)) (physicalCorrelation p A B)
    atTop (closedStrip p.β)
  duhamel : ∀ periodic A B (t : ℝ),
    Tendsto (fun L => Thermal.duhamel p.β (lengthH p periodic L)
      (Thermal.evolve t (lengthH p periodic L) (physicalRead A L)) (physicalRead B L))
      atTop (𝓝 ((p.β : ℂ)⁻¹ * ∫ u in (0:ℝ)..p.β, physicalCorrelation p A B (t + u * Complex.I)))
  anchors : ∀ {S : ℕ → Finset ℤ}, Exhausts S → ∀ A,
    Tendsto (fun n => expect p n (S n) (realize A n)) atTop (𝓝 (state p A))
  anchorStrip : ∀ {S : ℕ → Finset ℤ}, Exhausts S → ∀ {X Y : Family}, Quasi X → Quasi Y →
    TendstoLocallyUniformlyOn (exhaustCorrelation p S X Y) (correlation p X Y)
      atTop (closedStrip p.β)
  decay : 0 < xi p ∧ ∀ {X Y : Family} (hx : Local X) (hy : Local Y) (T : ℝ),
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℤ, ∀ z : ℂ, ‖z‖ ≤ T →
      ‖chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy z))‖ ≤
        A * Real.exp (-xi p * |(x:ℝ)|)
  moments : ∀ (k : ℕ) (T : ℝ),
    TendstoUniformlyOn (finiteMoment p q k) (lineMoment p q k) atTop (timeWindow T)
  conserved : ∀ t, HasSum (fun x : ℤ =>
    chainCov p (densityOp q 0) (flow p t (densityOp q x))) (susceptibility p q : ℂ)
  odd : ∀ k : ℕ, Odd k → ∀ t, lineMoment p q k t = 0
  second : ∀ T, TendstoUniformlyOn (finiteMoment p q 2)
    (tD (lineDiffusion p q)) atTop (timeWindow T)
  profile : HasProfile q p.β p.U p.μ p.h (lineDiffusion p q)
  current : diffusion (lineCurrent p q) = lineDiffusion p q
  greenKubo : ∀ t, tD (lineDiffusion p q) t = 2 * dbl (totalCorr p q) t
  spectrum : ∃! ν : Measure ℝ, IsFiniteMeasure ν ∧ ν.map ((-1 : ℝ) * ·) = ν ∧
      (∀ t, totalCorr p q t = cosineCorrelation ν t) ∧
      ∀ t : ℝ, 0 ≤ t → tD (lineDiffusion p q) t = ∫ ω, kernel t ω ∂ν
  imaginaryTime : ∀ periodic t,
    HasSum (fun x : ℤ => limUnder atTop (fun L =>
      (lengthDuhamel p periodic (currentAt q x) (currentAt q 0) t L).re))
      (cosineCorrelation (duhamelMeasure p.β (currentBochner p q).measure) t)
  variance : Tendsto (fun L : ℕ => openVariance p q L / L) atTop (𝓝 (susceptibility p q))
  response : ∀ a : ℝ, a ≠ 0 → 0 < thermalSusceptibility p q a ∧
    HasDerivAt (fieldDensity p q a) (thermalSusceptibility p q a) 0

theorem infiniteVolume (hβ : 0 < p.β) : InfiniteVolumeFacts p q where
  normalized := state_one p
  positive := state_square p
  faithful := state_faithful p
  mixing := state_mixing p
  invariant := translate_invariant_iff p
  kms := state_isKMSState p hβ
  unique := fun _ h => h.eq_state hβ
  expectation := fun hx => hx.tendsto_state p
  dynamics := fun periodic {_ _} hx hy => hx.lengthCorrelation_limit p periodic hy
  realization := physicalRead_represents
  physicalState := fun periodic {_ _} hx => hx.expectation p periodic
  physicalFlow := fun periodic {_ _} hx => hx.evolve_uniform p periodic
  strip := fun periodic => physicalCorrelation_limit p periodic hβ
  duhamel := fun periodic => physicalDuhamel_limit p periodic hβ
  anchors := fun hs => selected_expectation p hs
  anchorStrip := by
    intro S hs X Y hx hy
    exact hx.exhaustCorrelation_limit p hβ hy hs
  decay := ⟨xi_pos p, fun hx hy T => hx.cluster_localOrbit p hy T⟩
  moments := finiteMoment_uniform p q
  conserved := densityCov_sum p q
  odd := fun _ hk => oddMoment_eq_zero p q hk
  second := secondMoment_uniform p q
  profile := hasProfile p q
  current := lineCurrent_diffusion p q
  greenKubo := line_green_kubo p q
  spectrum := unique_current_measure p q
  imaginaryTime := lengthDuhamel_spectral p q hβ
  variance := openVariance_limit p q
  response := fun a ha => ⟨thermalSusceptibility_pos p q hβ ha, fieldDensity_hasDerivAt_zero p q a⟩

end Hubbard.Line
