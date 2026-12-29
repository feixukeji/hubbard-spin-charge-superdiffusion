module

public import Hubbard.LineModeEntire
public import Hubbard.LineDuhamel

/-!
# Green--Kubo with the current of the infinite Hubbard Hamiltonian

The trajectory, the even spectral measure, the thermal profile and their
identification all use the same model parameters. The space is the
zero-momentum completion of the infinite-volume covariance form.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
namespace Hubbard.Line

variable (p : Model) (q : Channel)

/-- Density of the extensive current in the completed space. -/
def lineCurrent (t : ℝ) : LineHilbert p := modeOrbit p 0 (currentAt_local q 0) t

theorem lineCurrent_orbit : Orbit (lineCurrent p q) :=
  modeOrbit_isOrbit p 0 (currentAt_local q 0)

theorem lineCurrent_shift (s t : ℝ) :
    lineCurrent p q (s+t) = modeFlow p 0 s (lineCurrent p q t) := by
  rw [lineCurrent, lineCurrent, modeFlow_modeOrbit, Complex.ofReal_add]

theorem lineCurrent_at_zero :
    lineCurrent p q 0 = vector p 0 (local_mem_span p (currentAt_local q 0)) := by
  rw [lineCurrent, Complex.ofReal_zero, modeOrbit_zero]

theorem lineCurrent_inner (s t : ℝ) :
    inner ℂ (lineCurrent p q s) (lineCurrent p q t) =
      ∑' x : ℤ, currentCorr p q x (t-s) := by
  have he : ofQuasi (currentAt_local q 0).adjoint.quasi =
      ofQuasi (currentAt_local q 0).quasi :=
    (ofQuasi_star (currentAt_local q 0).quasi).trans (star_currentOp q 0)
  rw [lineCurrent, lineCurrent, inner_modeOrbit_zero, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_sub]
  simp only [← currentCorrC_real, ← sumOrbit_current, sumOrbit, he]

theorem lineCurrent_correlation : Hubbard.correlation (lineCurrent p q) = totalCorr p q := by
  funext t
  rw [Hubbard.correlation, real_inner_eq_re_inner ℂ, lineCurrent_inner, sub_zero]
  exact Complex.re_tsum (summable_currentCorr p q t)

theorem lineCurrent_norm_sq (t : ℝ) : ‖lineCurrent p q t‖ ^ 2 = totalCorr p q 0 := by
  rw [(lineCurrent_orbit p q).norm_const, ← lineCurrent_correlation, Hubbard.correlation,
    real_inner_self_eq_norm_sq]

theorem integrated_norm_sq (t : ℝ) :
    ‖integrated (lineCurrent p q) t‖ ^ 2 = tD (lineDiffusion p q) t := by
  rw [(lineCurrent_orbit p q).green_kubo, lineCurrent_correlation, line_green_kubo]

/-- The analytic diffusion function defined by the Hilbert integral is
exactly the diffusion coefficient defined by the lattice second moment. -/
theorem lineCurrent_diffusion : diffusion (lineCurrent p q) = lineDiffusion p q := by
  funext t
  by_cases ht : t = 0
  · rw [ht, diffusion_zero, lineDiffusion, diffusionOfCorrelation_zero]
  · apply mul_left_cancel₀ ht
    exact (tD_diffusion (lineCurrent p q) t).trans (integrated_norm_sq p q t)

def currentThermal : InfiniteThermalProfile q p.β p.U p.μ p.h (diffusion (lineCurrent p q)) := by
  rw [lineCurrent_diffusion]
  exact thermalProfile p q

theorem currentProfile : HasProfile q p.β p.U p.μ p.h (diffusion (lineCurrent p q)) :=
  (currentThermal p q).hasProfile

/-- The unique even measure used for both ordinary and Duhamel responses. -/
def currentSpectral : OrbitSpectralRepresentation (lineCurrent p q) where
  orbit := lineCurrent_orbit p q
  spectral :=
    { measure := (currentBochner p q).measure
      finite := (currentBochner p q).finite
      correlation_representation := fun t => by
        rw [lineCurrent_correlation, (currentBochner p q).correlation_representation]
      positive := OrbitSpectralRepresentation.positive_of_orbit (lineCurrent_orbit p q)
      kernel_representation := fun t ht => by
        rw [lineCurrent_correlation, (currentBochner p q).kernel_representation t ht] }

def lineSpectral : SpectralRepresentation (lineDiffusion p q) :=
  { measure := (currentBochner p q).measure
    finite := (currentBochner p q).finite
    representation := fun t ht => by
      rw [line_green_kubo, (currentBochner p q).kernel_representation t ht] }

theorem currentSpectral_unique {ν : Measure ℝ} [hν : IsFiniteMeasure ν]
    (he : ν.map ((-1 : ℝ) * ·) = ν)
    (hc : ∀ t, Hubbard.correlation (lineCurrent p q) t = cosineCorrelation ν t) :
    ν = (currentSpectral p q).spectral.measure := by
  rw [lineCurrent_correlation] at hc
  exact ((totalCorr_positive p q).bochner_unique_even (continuous_totalCorr p q)).unique
    ⟨hν, he, hc⟩ ⟨(currentBochner p q).finite, currentBochner_even p q,
      (currentBochner p q).correlation_representation⟩

/-- Green--Kubo, including the regular extension of the kernel at zero frequency. -/
theorem green_kubo_full (t : ℝ) (ht : 0 ≤ t) :
    tD (lineDiffusion p q) t = ‖integrated (lineCurrent p q) t‖ ^ 2 ∧
    ‖integrated (lineCurrent p q) t‖ ^ 2 = 2 * dbl (totalCorr p q) t ∧
    2 * dbl (totalCorr p q) t = ∫ ω, kernel t ω ∂(lineSpectral p q).measure := by
  let _ := (currentBochner p q).finite
  refine ⟨(integrated_norm_sq p q t).symm, (integrated_norm_sq p q t).trans
    (line_green_kubo p q t), ?_⟩
  rw [funext (currentBochner p q).correlation_representation]
  exact dbl_cosineCorrelation _ t ht

theorem line_motion : Motion (lineDiffusion p q) :=
  lineCurrent_diffusion p q ▸ (lineCurrent_orbit p q).motion

theorem lineCurrent_shiba :
    diffusion (lineCurrent p .spin) =
      diffusion (lineCurrent ⟨p.β, -p.U, p.h, p.μ⟩ .charge) := by
  rw [lineCurrent_diffusion, lineCurrent_diffusion, lineDiffusion_shiba]

end Hubbard.Line
