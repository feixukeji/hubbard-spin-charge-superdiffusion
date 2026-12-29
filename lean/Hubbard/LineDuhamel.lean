module

public import Hubbard.LineStateSpectrum
public import Hubbard.LineSumKMS
public import Hubbard.LineGreenKubo

/-!
# The Duhamel measure at zero momentum

The connected Gram forms of finite spatial sums, divided by the number
of sites, converge to the Gram forms of the absolutely convergent
infinite spatial sum. The strip identity therefore applies directly to
the Hubbard spin and charge currents.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology

namespace Hubbard.Line

variable (p : Model) {X : Family}

theorem flow_spatialSum (a : ChainAlg) (n : ℕ) (t : ℝ) :
    flow p t (spatialSum n a) = spatialSum n (flow p t a) := by
  simp only [spatialSum, map_sum, translate_flow]

def sumCorr (hx : Local X) (t : ℝ) : ℝ := (sumOrbit p hx hx t).re

/-- The connected spatial sum is a limit of variances per site. -/
theorem sumCorr_mean_limit (hx : Local X) (ha : IsSelfAdjoint (ofQuasi hx.quasi)) (t : ℝ) :
    Tendsto (fun n : ℕ => stateCorr p (spatialSum n (ofQuasi hx.quasi)) t / (n : ℝ))
      atTop (𝓝 (sumCorr p hx t)) := by
  change star (ofQuasi hx.quasi) = ofQuasi hx.quasi at ha
  have hi : Summable (fun x : ℤ => chainCov p (star (ofQuasi hx.quasi))
      (translate x (flow p t (ofQuasi hx.quasi)))) := by
    rw [ha]
    exact hx.summable_chainCov_flow p hx t
  have ht := Complex.continuous_re.continuousAt.tendsto.comp (chainCov_mean_limit p hi)
  simp only [Function.comp_def, ← Complex.ofReal_natCast, Complex.div_ofReal_re, ha] at ht
  simpa only [sumCorr, sumOrbit_real, stateCorr, flow_spatialSum] using ht

theorem positive_sumCorr (hx : Local X) (ha : IsSelfAdjoint (ofQuasi hx.quasi)) :
    PositiveCorrelation (sumCorr p hx) := by
  let c (n : ℕ) := stateCorr p (spatialSum n (ofQuasi hx.quasi))
  have hp (n : ℕ) : PositiveCorrelation (c n) := positive_stateCorr p _
  have ht (t : ℝ) : Tendsto (fun n => c n t / (n:ℝ)) atTop (𝓝 (sumCorr p hx t)) :=
    sumCorr_mean_limit p hx ha t
  constructor
  · intro t
    exact tendsto_nhds_unique (ht (-t))
      ((ht t).congr (fun n => by rw [(hp n).even]))
  · intro ι S w s
    have hlim : Tendsto (fun n : ℕ => ∑ i ∈ S, ∑ j ∈ S,
        w i * w j * (c n (s i - s j) / (n:ℝ))) atTop
        (𝓝 (∑ i ∈ S, ∑ j ∈ S, w i * w j * sumCorr p hx (s i - s j))) := by
      exact tendsto_finsetSum S fun i _ => tendsto_finsetSum S fun j _ =>
        (ht (s i - s j)).const_mul (w i * w j)
    apply ge_of_tendsto hlim
    filter_upwards with n
    simp only [← mul_div_assoc, ← Finset.sum_div]
    exact div_nonneg ((hp n).gram_nonneg S w s) (by positivity)

theorem continuous_sumCorr (hx : Local X) : Continuous (sumCorr p hx) :=
  Complex.continuous_re.comp ((hx.entire_sumOrbit p hx).continuous.comp Complex.continuous_ofReal)

def sumBochner (hx : Local X) (ha : IsSelfAdjoint (ofQuasi hx.quasi)) :
    BochnerInput (sumCorr p hx) :=
  (positive_sumCorr p hx ha).bochnerInput (continuous_sumCorr p hx)

theorem sumOrbit_duhamel (hβ : 0 < p.β) (hx : Local X) (ha : IsSelfAdjoint (ofQuasi hx.quasi)) :
    stripAverage p.β (sumOrbit p hx hx) =
      cosineCorrelation (duhamelMeasure p.β (sumBochner p hx ha).measure) := by
  let b := sumBochner p hx ha
  let _ := b.finite
  funext t
  refine (sumOrbit_strip p hβ hx hx).duhamel_eq hβ b.correlation_representation ?_ t
  intro s
  rw [← Complex.ofReal_neg]
  exact (b.positive.even s).trans (b.correlation_representation s)

variable (q : Channel)

theorem totalCorr_positive : PositiveCorrelation (totalCorr p q) := by
  have he : totalCorr p q = sumCorr p (currentAt_local q 0) :=
    (funext (re_sumOrbit_current p q)).symm
  rw [he]
  exact positive_sumCorr p _ (star_currentOp q 0)

def currentBochner : BochnerInput (totalCorr p q) :=
  (totalCorr_positive p q).bochnerInput (continuous_totalCorr p q)

theorem currentBochner_even :
    (currentBochner p q).measure.map ((-1 : ℝ) * ·) = (currentBochner p q).measure :=
  (totalCorr_positive p q).bochnerInput_even (continuous_totalCorr p q)

/-- The imaginary-time average of the spatial sum of the actual connected
Hubbard current autocorrelation. -/
def totalDuhamel : ℝ → ℝ :=
  stripAverage p.β (sumOrbit p (currentAt_local q 0) (currentAt_local q 0))

theorem totalDuhamel_eq (hβ : 0 < p.β) :
    totalDuhamel p q = cosineCorrelation (duhamelMeasure p.β (currentBochner p q).measure) := by
  let b := currentBochner p q
  let _ := b.finite
  funext t
  refine (sumOrbit_strip p hβ (currentAt_local q 0) (currentAt_local q 0)).duhamel_eq hβ ?_ ?_ t
  · exact fun s => (re_sumOrbit_current p q s).trans (b.correlation_representation s)
  · intro s
    rw [← Complex.ofReal_neg, re_sumOrbit_current, b.positive.even, b.correlation_representation]

theorem duhamel_green_kubo (hβ : 0 < p.β) {t : ℝ} (ht : 0 ≤ t) :
    2 * dbl (totalDuhamel p q) t =
      ∫ ω, kernel t ω ∂duhamelMeasure p.β (currentBochner p q).measure := by
  let _ := (currentBochner p q).finite
  rw [totalDuhamel_eq p q hβ, dbl_cosineCorrelation _ _ ht]

/-- Equation (compareE) for the actual thermodynamic Hubbard currents. -/
theorem line_compareE (hβ : 0 < p.β) {t : ℝ} (ht : 0 < t) :
    0 ≤ tD (lineDiffusion p q) t - 2 * dbl (totalDuhamel p q) t ∧
    tD (lineDiffusion p q) t - 2 * dbl (totalDuhamel p q) t ≤ p.β^2 * totalCorr p q 0 := by
  let _ := (currentBochner p q).finite
  rw [line_green_kubo, (currentBochner p q).kernel_representation t ht,
    duhamel_green_kubo p q hβ ht.le, ← (currentBochner p q).mass]
  exact compareE p.β t _

end Hubbard.Line

