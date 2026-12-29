module

public import Hubbard.LineOrbitPair
public import Hubbard.LineKMSLocal
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-!
# The KMS strip for infinite spatial sums

Cyclicity reverses displacement and complex time. Uniform bounds over the
infinite horizontal strip follow from Cauchy–Schwarz for centred spatial
sums and stationarity of the analytic orbits. This does not require a
clustering constant uniform over the whole real-time axis.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped ComplexOrder

namespace Hubbard.Line

variable (p : Model) {X Y : Family}

/-- KMS cyclicity for a connected two-point function. -/
theorem chainCov_orbit_kms (hβ : 0 < p.β) (hx : Local X) (hy : Local Y)
    (x : ℤ) (z : ℂ) :
    chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy (p.β * Complex.I + z))) =
      chainCov p (ofQuasi hy.quasi) (translate (-x) (localOrbit p hx (-z))) := by
  have ht := chainCov_translate_pair p (ofQuasi hx.quasi)
    (localOrbit p hy (p.β * Complex.I + z)) (-x) 0
  rw [translate_zero, zero_sub, neg_neg] at ht
  change chainCov p (translate (-x) (ofQuasi hx.quasi))
    (localOrbit p hy (p.β * Complex.I + z)) = _ at ht
  have hs := chainCov_orbit_shift p hy hx (-x) z 0
  rw [localOrbit_zero, zero_sub] at hs
  rw [← ht, ← hs, chainCov, chainCov,
    (state_isKMS p hβ).orbit_identity hβ hy, state_localOrbit, state_localOrbit,
    mul_comm (state p (ofQuasi hy.quasi))]

/-- Upper KMS boundary with reversal of both slots and of time. -/
theorem sumOrbit_kms (hβ : 0 < p.β) (hx : Local X) (hy : Local Y) (z : ℂ) :
    sumOrbit p hx hy (p.β * Complex.I + z) = sumOrbit p hy hx (-z) := by
  unfold sumOrbit
  exact (tsum_congr (chainCov_orbit_kms p hβ hx hy · z)).trans (by
    exact (Equiv.neg ℤ).tsum_eq (fun x => chainCov p (ofQuasi hy.quasi)
      (translate x (localOrbit p hx (-z)))))

/-- Cauchy–Schwarz applied to the two centred observables. -/
theorem norm_chainCov_sq_le (a b : ChainAlg) :
    ‖chainCov p (star a) b‖ ^ 2 ≤ ‖chainCov p (star a) a‖ * ‖chainCov p (star b) b‖ := by
  let c (v : ChainAlg) := v - state p v • (1 : ChainAlg)
  have h (u v : ChainAlg) : positiveState p (star (c u) * c v) = chainCov p (star u) v := by
    simp only [positiveState_apply, c, chainCov, star_sub, star_smul, star_one, mul_sub, sub_mul,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub, map_smul, state_one,
      state_star, smul_eq_mul]
    ring
  simpa only [h] using PositiveLinearMap.norm_map_star_mul_sq_le (positiveState p) (c a) (c b)

/-- The same inequality for spatial sums, via their normalized finite averages. -/
theorem norm_sum_chainCov_sq_le {a b : ChainAlg}
    (hab : Summable (fun x : ℤ => chainCov p (star a) (translate x b)))
    (ha : Summable (fun x : ℤ => chainCov p (star a) (translate x a)))
    (hb : Summable (fun x : ℤ => chainCov p (star b) (translate x b))) :
    ‖∑' x : ℤ, chainCov p (star a) (translate x b)‖ ^ 2 ≤
      ‖∑' x : ℤ, chainCov p (star a) (translate x a)‖ *
      ‖∑' x : ℤ, chainCov p (star b) (translate x b)‖ := by
  refine le_of_tendsto_of_tendsto ((chainCov_mean_limit p hab).norm.pow 2)
    (((chainCov_mean_limit p ha).norm).mul (chainCov_mean_limit p hb).norm) ?_
  filter_upwards with n
  simp only [norm_div, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (norm_chainCov_sq_le p _ _) (sq_nonneg _)

/-- Only the imaginary part of the time enters this estimate. -/
theorem norm_sumOrbit_sq_le (hx : Local X) (hy : Local Y) (z : ℂ) :
    ‖sumOrbit p hx hy z‖ ^ 2 ≤
      ‖sumOrbit p hx hx.adjoint 0‖ * ‖sumOrbit p hy.adjoint hy (z - star z)‖ := by
  have he : star (ofQuasi hx.adjoint.quasi) = ofQuasi hx.quasi := by
    rw [ofQuasi_star hx.quasi, star_star]
  have hab : Summable (fun x : ℤ => chainCov p (star (ofQuasi hx.adjoint.quasi))
      (translate x (localOrbit p hy z))) := by
    rw [he]
    exact hx.summable_chainCov_orbit p hy z
  have ha : Summable (fun x : ℤ => chainCov p (star (ofQuasi hx.adjoint.quasi))
      (translate x (ofQuasi hx.adjoint.quasi))) := by
    rw [he]
    simpa only [localOrbit_zero] using hx.summable_chainCov_orbit p hx.adjoint 0
  have hb : Summable (fun x : ℤ => chainCov p (star (localOrbit p hy z))
      (translate x (localOrbit p hy z))) := by
    simp only [chainCov_star_orbit]
    exact hy.adjoint.summable_chainCov_orbit p hy _
  simpa only [sumOrbit, he, localOrbit_zero, chainCov_star_orbit] using
    norm_sum_chainCov_sq_le p hab ha hb

/-- A finite uniform bound on the entire horizontal strip, including its edges. -/
theorem sumOrbit_bounded (hx : Local X) (hy : Local Y) (β : ℝ) :
    ∃ C : ℝ, ∀ z ∈ closedStrip β, ‖sumOrbit p hx hy z‖ ≤ C := by
  have hc : Continuous (fun s : ℝ => sumOrbit p hy.adjoint hy (2 * s * Complex.I)) :=
    (hy.adjoint.entire_sumOrbit p hy).continuous.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  obtain ⟨M, hm⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := β)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨Real.sqrt (‖sumOrbit p hx hx.adjoint 0‖ * M), fun z hz => Real.le_sqrt_of_sq_le ?_⟩
  refine (norm_sumOrbit_sq_le p hx hy z).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  have he : z - star z = 2 * (z.im : ℂ) * Complex.I := by
    rw [Complex.star_def, Complex.sub_conj, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [he]
  exact hm z.im hz

/-- The full KMS strip for the summed infinite-chain correlation. -/
theorem sumOrbit_strip (hβ : 0 < p.β) (hx : Local X) (hy : Local Y) :
    KMSStrip p.β (fun t => sumOrbit p hx hy (t : ℂ))
      (fun t => sumOrbit p hy hx (-(t : ℂ))) (sumOrbit p hx hy) := by
  have hd := hx.entire_sumOrbit p hy
  refine ⟨hd.continuous.continuousOn, hd.differentiableOn, sumOrbit_bounded p hx hy _,
    fun _ => rfl, fun t => ?_⟩
  rw [add_comm, sumOrbit_kms p hβ]

variable (q : Channel)

theorem sumOrbit_current (z : ℂ) :
    sumOrbit p (currentAt_local q 0) (currentAt_local q 0) z =
      ∑' x : ℤ, currentCorrC p q x z := by
  unfold sumOrbit
  apply tsum_congr
  intro x
  have ht : translate x (localOrbit p (currentAt_local q 0) z) =
      localOrbit p (currentAt_local q x) z := by
    have ht' := currentAt_translates q 0 x
    rw [zero_add] at ht'
    exact translate_act p ht' (currentAt_local _ _) (currentAt_local _ _) _
  rw [ht, chainCov, show ofQuasi (currentAt_local q 0).quasi = currentOp q 0 from rfl,
    state_currentOp, zero_mul, sub_zero]
  rfl

theorem re_sumOrbit_current (t : ℝ) :
    (sumOrbit p (currentAt_local q 0) (currentAt_local q 0) t).re = totalCorr p q t := by
  simp only [sumOrbit_current, currentCorrC_real, Complex.re_tsum (summable_currentCorr p q t),
    totalCorr]

end Hubbard.Line
