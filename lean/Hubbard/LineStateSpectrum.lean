module

public import Hubbard.LineOrbitPair
public import Hubbard.KMSDuhamel
public import Hubbard.Bochner

/-!
# Spectra of observables in the infinite-chain state

The centred Gram forms are positive squares in the thermodynamic state.
This yields the canonical even measure for each observable in the
completed CAR algebra. For self-adjoint observables, the real part of
the connected KMS interpolation has the corresponding Duhamel spectrum.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
open scoped ComplexOrder

namespace Hubbard.Line

variable (p : Model)

def stateCorr (a : ChainAlg) (t : ℝ) : ℝ :=
  (chainCov p (star a) (flow p t a)).re

theorem continuous_stateCorr (a : ChainAlg) : Continuous (stateCorr p a) := by
  exact Complex.continuous_re.comp
    (((state p).continuous.comp ((continuous_flow p a).const_mul (star a))).sub
      (((state p).continuous.comp (continuous_flow p a)).const_mul (state p (star a))))

theorem star_chainCov (a b : ChainAlg) :
    star (chainCov p a b) = chainCov p (star b) (star a) := by
  rw [chainCov, chainCov, star_sub, star_mul, ← state_star, ← state_star, ← state_star, star_mul]

theorem stateCorr_even (a : ChainAlg) (t : ℝ) :
    stateCorr p a (-t) = stateCorr p a t := by
  have h := star_chainCov p (star a) (flow p t a)
  rw [star_star, ← map_star, ← chainCov_flow p (-t) (flow p t (star a)),
    ← flow_add, neg_add_cancel, flow_zero] at h
  rw [stateCorr, ← h, Complex.star_def, Complex.conj_re, stateCorr]

theorem stateCorr_pair (a : ChainAlg) (s t : ℝ) :
    (chainCov p (star (flow p s a)) (flow p t a)).re = stateCorr p a (s-t) := by
  rw [← stateCorr_even, neg_sub, stateCorr, ← chainCov_flow p s (star a),
    ← flow_add, add_sub_cancel, map_star]

/-- Real Gram positivity for the connected correlation in the full algebra. -/
theorem positive_stateCorr (a : ChainAlg) : PositiveCorrelation (stateCorr p a) := by
  refine ⟨stateCorr_even p a, ?_⟩
  intro ι S w s
  let A (i : ι) := (w i : ℂ) • flow p (s i) a
  have h := (Complex.nonneg_iff.mp (chainCov_square_nonneg p (∑ i ∈ S, A i))).1
  rw [chainCov_finset_sum] at h
  simp only [A, Complex.re_sum, star_smul, Complex.star_def, Complex.conj_ofReal,
    chainCov_smul_smul, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, stateCorr_pair] at h
  exact h

def stateBochner (a : ChainAlg) : BochnerInput (stateCorr p a) :=
  (positive_stateCorr p a).bochnerInput (continuous_stateCorr p a)

theorem stateBochner_even (a : ChainAlg) :
    (stateBochner p a).measure.map ((-1 : ℝ) * ·) = (stateBochner p a).measure :=
  (positive_stateCorr p a).bochnerInput_even (continuous_stateCorr p a)

theorem KMSStrip.const (β : ℝ) (c : ℂ) :
    KMSStrip β (fun _ => c) (fun _ => c) (fun _ => c) :=
  ⟨continuousOn_const, differentiableOn_const _, ⟨‖c‖, fun _ _ => le_rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- Subtracting the time-independent product of means preserves the strip. -/
theorem connected_kms (hβ : 0 < p.β) (a b : ChainAlg) :
    ∃ f : ℂ → ℂ, KMSStrip p.β (fun t => chainCov p a (flow p t b))
      (fun t => chainCov p (flow p t b) a) f := by
  obtain ⟨f, hf⟩ := state_kms p hβ b a
  refine ⟨f - fun _ => state p a * state p b, ?_⟩
  simpa only [chainCov, state_invariant, Pi.sub_def, mul_comm (state p b) (state p a)] using
    hf.sub (KMSStrip.const p.β (state p a * state p b))

/-- Vertical average of the real part of a KMS strip. -/
def stripAverage (β : ℝ) (f : ℂ → ℂ) (t : ℝ) : ℝ :=
  β⁻¹ * ∫ u in (0:ℝ)..β, (f (t + u * Complex.I)).re

theorem state_duhamel_eq (hβ : 0 < p.β) {a : ChainAlg} (ha : IsSelfAdjoint a)
    {f : ℂ → ℂ} (hf : KMSStrip p.β (fun t => chainCov p a (flow p t a))
      (fun t => chainCov p (flow p t a) a) f) (t : ℝ) :
    stripAverage p.β f t = cosineCorrelation (duhamelMeasure p.β (stateBochner p a).measure) t := by
  let _ := (stateBochner p a).finite
  change star a = a at ha
  refine hf.duhamel_eq hβ ?_ ?_ t
  · intro s
    rw [← (stateBochner p a).correlation_representation, stateCorr, ha]
  · intro s
    have he := star_chainCov p a (flow p s a)
    rw [← map_star, ha] at he
    rw [← he, Complex.star_def, Complex.conj_re,
      ← (stateBochner p a).correlation_representation, stateCorr, ha]

/-- Both the KMS extension and the spectral measure in this formula are
constructed from the infinite-volume Gibbs state. -/
theorem state_duhamel (hβ : 0 < p.β) {a : ChainAlg} (ha : IsSelfAdjoint a) :
    ∃ f : ℂ → ℂ, KMSStrip p.β (fun t => chainCov p a (flow p t a))
      (fun t => chainCov p (flow p t a) a) f ∧
      stripAverage p.β f = cosineCorrelation (duhamelMeasure p.β (stateBochner p a).measure) := by
  obtain ⟨f, hf⟩ := connected_kms p hβ a a
  exact ⟨f, hf, funext (state_duhamel_eq p hβ ha hf)⟩

end Hubbard.Line

