module

public import Hubbard.TraceCurve
public import Hubbard.TraceLpCurve
public import Hubbard.TraceSeriesDrift

/-!
# An integrable bound for marked drift differences

The real interpolation nodes give an L² bound on the sum of the disk
majorants. On the smaller real interval Cauchy's estimate and the mean
value theorem control all differences on one event of probability one.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceLog

theorem memLp_driftMass (q : ℕ) : MemLp (driftMass q) 2 prob := by
  unfold driftMass
  refine memLp_finsetSum _ fun i _ => ?_
  have h : MemLp (X q (driftUnitNode q i)) 2 prob := by
    simpa using memLp_X q 1 (driftUnitNode q i)
  exact h.norm.const_mul _

theorem lpNorm_driftMass_le (q : ℕ) (R : ℝ) (hR : 0 < R) :
    lpNorm (driftMass q) 2 prob ≤ Real.exp 2 ^ q * (2 * Real.exp (10*R^2) / R^q) := by
  let Y := fun (i : Fin (q+1)) (ω : Ω) => ‖X q (driftUnitNode q i) ω‖
  have hm (i : Fin (q+1)) : MemLp (X q (driftUnitNode q i)) 2 prob := by
    simpa using memLp_X q 1 (driftUnitNode q i)
  have he : driftMass q = ∑ i, nodeMass q i • Y i := by
    funext ω
    simp only [driftMass, Y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  refine (lpNorm_sum_le (fun i _ => (hm i).norm.const_smul (nodeMass q i))
    (by norm_num)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (nodeMass_le q) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (nodeMass_nonneg q i),
    lpNorm_norm (hm i).aestronglyMeasurable]
  refine mul_le_mul_of_nonneg_left ?_ (nodeMass_nonneg q i)
  simpa using lpNorm_X_le_div q 1 (driftUnitNode q i) le_rfl (abs_driftUnitNode_le q i) R hR

def driftMajorant (z : ℂ) (ω : Ω) := ∑' q : ℕ, ‖z‖^q * driftMass q ω

theorem memLp_driftMajorant (z : ℂ) : MemLp (driftMajorant z) 2 prob := by
  let R := 2 * Real.exp 2 * (‖z‖ + 1)
  have hR : 0 < R := by unfold R; positivity
  have hr : ‖z‖ * Real.exp 2 / R < 1 := by
    rw [div_lt_one hR]
    unfold R
    nlinarith [Real.exp_pos 2, mul_nonneg (norm_nonneg z) (Real.exp_pos 2).le]
  let Y := fun q : ℕ => ‖z‖^q • driftMass q
  have hm (q) : MemLp (Y q) 2 prob := (memLp_driftMass q).const_smul _
  have hs : Summable (fun q => lpNorm (Y q) 2 prob) := by
    refine Summable.of_nonneg_of_le (fun _ => lpNorm_nonneg) ?_
      ((summable_geometric_of_lt_one (by positivity) hr).mul_left (2 * Real.exp (10*R^2)))
    intro q
    rw [show Y q = ‖z‖^q • driftMass q from rfl, lpNorm_const_smul, coe_nnNorm,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg z) q), div_pow, mul_pow]
    refine (mul_le_mul_of_nonneg_left (lpNorm_driftMass_le q R hR) (by positivity)).trans_eq ?_
    unfold R
    ring_nf
  let S := fun n => ∑ q ∈ range n, Y q
  have hi (n) : MemLp (S n) 2 prob := memLp_finsetSum' _ fun i _ => hm i
  have hb (n) : eLpNorm (S n) 2 prob ≤ ENNReal.ofReal (∑' q, lpNorm (Y q) 2 prob) := by
    rw [← ofReal_lpNorm (hi n)]
    exact ENNReal.ofReal_le_ofReal ((lpNorm_sum_le (s := range n) (fun i _ => hm i)
      (by norm_num)).trans (hs.sum_le_tsum _ fun _ _ => lpNorm_nonneg))
  have ht : ∀ᵐ ω ∂prob, Tendsto (fun n => S n ω) atTop (𝓝 (driftMajorant z ω)) := by
    filter_upwards [ae_summable_driftMass z] with ω hω
    simpa only [S, Y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, driftMajorant] using
      hω.hasSum.tendsto_sum_nat
  have hmeas (n) := (hi n).aestronglyMeasurable
  exact (Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hb) hmeas
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas ht) ht).trans_lt ENNReal.ofReal_lt_top

theorem integrable_marked_majorant (z : ℂ) :
    Integrable (fun ω => ‖m ω‖ * (2 * driftMajorant z ω)) prob := by
  let _ := TraceLp.two
  exact ((memLp_m (p := 2) (by finiteness)).norm.mul
    ((memLp_driftMajorant z).const_mul 2) (r := 1)).integrable le_rfl

private theorem poly_sub_le (P : Polynomial ℂ) (M : ℝ)
    (hP : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖P.eval w‖ ≤ M)
    {x y : ℝ} (hx : x ∈ Set.Ioo (-(1/2:ℝ)) (1/2))
    (hy : y ∈ Set.Ioo (-(1/2:ℝ)) (1/2)) :
    ‖P.eval (x:ℂ) - P.eval (y:ℂ)‖ ≤ 2 * M * ‖x-y‖ := by
  have hb (t : ℝ) (ht : t ∈ Set.Ioo (-(1/2:ℝ)) (1/2)) :
      ‖P.derivative.eval (t:ℂ)‖ ≤ 2 * M := by
    have hc : ∀ w ∈ Metric.sphere (t:ℂ) (1/2), ‖P.eval w‖ ≤ M := by
      intro w hw
      apply hP
      have h := norm_sub_norm_le w (t:ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h
      rw [Metric.mem_sphere, dist_eq_norm] at hw
      linarith only [h, hw, abs_lt.mpr ht]
    have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0:ℝ) < 1/2) P.differentiable.diffContOnCl hc
    rw [Polynomial.deriv] at h
    exact h.trans_eq (by rw [one_div, div_inv_eq_mul, mul_comm])
  exact (convex_Ioo (𝕜 := ℝ) (-(1/2:ℝ)) (1/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s : ℝ => P.eval (s:ℂ)) (f' := fun t => P.derivative.eval (t:ℂ))
    (fun t _ => (P.hasDerivAt (t:ℂ)).comp_ofReal.hasDerivWithinAt) hb hy hx

theorem ae_series_sub_le (z : ℂ) :
    ∀ᵐ ω ∂prob, ∀ x ∈ Set.Ioo (-(1/2:ℝ)) (1/2), ∀ y ∈ Set.Ioo (-(1/2:ℝ)) (1/2),
      ‖series z x ω - series z y ω‖ ≤ 2 * driftMajorant z ω * ‖x-y‖ := by
  filter_upwards [ae_all_X_eq_eval, ae_summable_driftMass z] with ω hω hs
  have he (t : ℝ) (ht : t ∈ Set.Ioo (-(1/2:ℝ)) (1/2)) :
      HasSum (fun q => z^q * X q t ω) (series z t ω) := by
    have ht' : ‖(t:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_lt.mpr ht]
    refine (Summable.of_norm_bounded hs fun q => ?_).hasSum
    rw [norm_mul, norm_pow, hω]
    exact mul_le_mul_of_nonneg_left (driftMass_le hω q ht') (by positivity)
  intro x hx y hy
  refine ((he x hx).sub (he y hy)).norm_le_of_bounded
    ((hs.hasSum.mul_left 2).mul_right ‖x-y‖) fun q => ?_
  rw [← mul_sub, norm_mul, norm_pow]
  rw [hω q x, hω q y]
  have hb := poly_sub_le (XPoly q ω) (driftMass q ω) (fun _ => driftMass_le hω q) hx hy
  refine (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ ‖z‖^q)).trans_eq ?_
  rw [← mul_assoc, mul_left_comm (‖z‖^q) 2]

theorem ae_marked_lipschitz (z : ℂ) :
    ∀ᵐ ω ∂prob, LipschitzOnWith (Real.nnabs (‖m ω‖ * (2 * driftMajorant z ω)))
      (fun ξ => m ω * H (series z ξ ω)) (Set.Ioo (-(1/2:ℝ)) (1/2)) := by
  filter_upwards [ae_series_sub_le z] with ω hω
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  rw [← mul_sub, norm_mul, Real.norm_eq_abs (H _ - H _), Real.coe_nnabs]
  refine (mul_le_mul_of_nonneg_left ((abs_H_sub_le ..).trans (hω x hx y hy))
    (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

end Hubbard.TraceSystem
