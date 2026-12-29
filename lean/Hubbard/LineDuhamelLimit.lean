module

public import Hubbard.LineDuhamel

/-!
# From matrix Duhamel integrals to the infinite-chain response

For any two quasi-local families the full complex Duhamel matrix
integral has a thermodynamic limit. For the actual bond currents the
real parts of these limits sum absolutely in space, and their sum
is the previously identified zero-momentum KMS average.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

variable (p : Model) {X Y : Family}

/-- Finite-box Duhamel product with actual real-time evolution in its first slot. -/
def boxDuhamel (X Y : Family) (t : ℝ) (n : ℕ) : ℂ :=
  let K := Chain.H (2*n+1) p.U p.μ p.h
  Thermal.duhamel p.β K (Thermal.evolve t K (X n)) (Y n)

theorem boxDuhamel_eq (X Y : Family) (t : ℝ) (n : ℕ) :
    boxDuhamel p X Y t n = (p.β : ℂ)⁻¹ *
      ∫ u in (0:ℝ)..p.β, boxCorrelation p X Y n (t + u * Complex.I) := by
  simp only [boxDuhamel, Thermal.duhamel]
  apply congrArg ((p.β:ℂ)⁻¹ * ·)
  apply intervalIntegral.integral_congr
  intro u _
  have he : Complex.I * (t + u * Complex.I) = -(u : ℂ) + Complex.I * t := by
    rw [mul_add, mul_left_comm, Complex.I_mul_I, mul_neg_one, add_comm]
  dsimp only
  rw [boxCorrelation, he, ← act_compose, finite, expect, Pi.mul_apply, act, conj_imaginaryEvolve,
    H_full, act_evolve]

private theorem strip_mem (hβ : 0 < p.β) (t : ℝ) {u : ℝ} (hu : u ∈ Set.uIoc 0 p.β) :
    (t:ℂ) + u * Complex.I ∈ closedStrip p.β := by
  rw [Set.uIoc_of_le hβ.le] at hu
  simpa [closedStrip] using (show u ∈ Set.Icc 0 p.β from ⟨hu.1.le, hu.2⟩)

/-- Dominated convergence of the finite matrix integral along the full
sequence of boxes. The limiting operator need not be analytic. -/
theorem Quasi.duhamel_limit (hx : Quasi X) (hβ : 0 < p.β) (hy : Quasi Y) (t : ℝ) :
    Tendsto (boxDuhamel p X Y t) atTop
      (𝓝 ((p.β : ℂ)⁻¹ * ∫ u in (0:ℝ)..p.β, correlation p X Y (t + u * Complex.I))) := by
  have hg : Continuous (fun u : ℝ => (t:ℂ) + u * Complex.I) := by fun_prop
  obtain ⟨A,hA,ha⟩ := hx.bounded
  obtain ⟨B,hB,hb⟩ := hy.bounded
  have h : Tendsto (fun n => ∫ u in (0:ℝ)..p.β, boxCorrelation p X Y n (t + u * Complex.I))
      atTop (𝓝 (∫ u in (0:ℝ)..p.β, correlation p X Y (t + u * Complex.I))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B*A)
      (Eventually.of_forall (fun n =>
        ((differentiable_boxCorrelation p X Y n).continuous.comp hg).aestronglyMeasurable))
      ?_ intervalIntegrable_const (Eventually.of_forall fun u hu =>
        (hx.correlation_limit p hβ hy).tendsto_at (strip_mem p hβ t hu))
    filter_upwards [ha, hb] with n han hbn
    exact Eventually.of_forall fun u hu =>
      (norm_boxCorrelation_strip p X Y hβ n _ (strip_mem p hβ t hu)).trans
        (mul_le_mul hbn han (norm_nonneg _) hB.le)
  exact (h.const_mul _).congr fun n => (boxDuhamel_eq p X Y t n).symm

variable (q : Channel)

/-- Limit at fixed bond separation, without postulating an infinite-volume
imaginary-time product. -/
theorem currentDuhamel_limit (hβ : 0 < p.β) (x : ℤ) (t : ℝ) :
    Tendsto (fun n => (boxDuhamel p (currentAt q x) (currentAt q 0) t n).re)
      atTop (𝓝 (stripAverage p.β (currentCorrC p q x) t)) := by
  have hc : correlation p (currentAt q x) (currentAt q 0) = currentCorrC p q x := by
    funext z
    rw [currentCorrC, currentOp, localOrbit, expOrbit, ← ofQuasi_mul, state_ofQuasi]
    rfl
  have ht := (currentAt_local q x).quasi.duhamel_limit p hβ (currentAt_local q 0).quasi t
  rw [hc] at ht
  have hi : IntervalIntegrable (fun u : ℝ => currentCorrC p q x (t + u * Complex.I))
      volume 0 p.β := ((entire_currentCorrC p q x).continuous.comp
        (show Continuous (fun u : ℝ => (t:ℂ) + u * Complex.I) by fun_prop)).intervalIntegrable _ _
  have he := Complex.reCLM.intervalIntegral_comp_comm hi
  have hr := Complex.continuous_re.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, ← Complex.ofReal_inv, Complex.re_ofReal_mul, stripAverage,
    ← show (∫ u in (0:ℝ)..p.β, (currentCorrC p q x (t + u * Complex.I)).re) =
      (∫ u in (0:ℝ)..p.β, currentCorrC p q x (t + u * Complex.I)).re from he] using hr

/-- The imaginary-time integral commutes with the absolutely convergent
spatial sum at every fixed real time. -/
theorem hasSum_currentDuhamel (hβ : 0 < p.β) (t : ℝ) :
    HasSum (fun x : ℤ => stripAverage p.β (currentCorrC p q x) t) (totalDuhamel p q t) := by
  obtain ⟨A,_,ha⟩ := currentCorrC_cluster p q (|t|+p.β)
  let S := sumOrbit p (currentAt_local q 0) (currentAt_local q 0)
  have hi : HasSum (fun x : ℤ =>
      ∫ u in (0:ℝ)..p.β, (currentCorrC p q x (t + u * Complex.I)).re)
      (∫ u in (0:ℝ)..p.β, (S (t + u * Complex.I)).re) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun x _ => A * Real.exp (-xi p * |(x:ℝ)|)) ?_ ?_ ?_ intervalIntegrable_const ?_
    · exact fun x => (Complex.continuous_re.comp ((entire_currentCorrC p q x).continuous.comp
        (show Continuous (fun u : ℝ => (t:ℂ) + u * Complex.I) by fun_prop))).aestronglyMeasurable
    · intro x
      refine Eventually.of_forall fun u hu => ?_
      rw [Set.uIoc_of_le hβ.le] at hu
      rw [Real.norm_eq_abs]
      apply (Complex.abs_re_le_norm _).trans
      apply ha
      apply (norm_add_le _ _).trans
      simpa only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hu.1, mul_one] using add_le_add_right hu.2 |t|
    · exact Eventually.of_forall fun _ _ => (summable_exp_int (xi_pos p)).mul_left A
    · refine Eventually.of_forall fun u _ => ?_
      have hs : Summable (fun x => currentCorrC p q x (t + u * Complex.I)) := by
        simpa only [pow_zero, one_mul] using summable_currentCorrC_moment p q 0 (t + u * Complex.I)
      unfold S
      rw [sumOrbit_current, Complex.re_tsum hs]
      exact (Summable.of_norm_bounded hs.norm fun x => by
        rw [Real.norm_eq_abs]
        exact Complex.abs_re_le_norm _).hasSum
  exact hi.mul_left _

/-- Limit in each finite-box Duhamel correlation, followed by the spatial
sum, equals the cosine transform of the constructed Duhamel measure. -/
theorem matrixDuhamel_spectral (hβ : 0 < p.β) (t : ℝ) :
    HasSum (fun x : ℤ => limUnder atTop (fun n =>
      (boxDuhamel p (currentAt q x) (currentAt q 0) t n).re))
      (cosineCorrelation (duhamelMeasure p.β (currentBochner p q).measure) t) := by
  rw [← totalDuhamel_eq p q hβ]
  exact (hasSum_currentDuhamel p q hβ t).congr_fun fun x =>
    (currentDuhamel_limit p q hβ x t).limUnder_eq

end Hubbard.Line

