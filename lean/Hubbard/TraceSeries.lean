module

public import Hubbard.TraceMeshDecay
public import Hubbard.TraceMeshPoly
public import Hubbard.TraceCoeffMoment

/-!
# Identification of the counter series with the spectral trace

The geometric coefficient bounds are uniform in the mesh size. Passing to
the dyadic limit at a fixed partial sum yields summable errors in the
partial-sum index, hence almost sure convergence to the direct trace.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica Finset

private theorem summable_ae {Y : ℕ → Ω → ℂ}
    (hm : ∀ d, AEStronglyMeasurable (Y d) prob) {C : ℝ} (h : ∀ d,
      eLpNorm (Y d) 1 prob ≤ ENNReal.ofReal (C*(1/2:ℝ)^d)) :
    ∀ᵐ ω ∂prob, Summable fun d => ‖Y d ω‖ := by
  have hs := ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    C).tsum_ofReal_lt_top
  have hme (i : ℕ) : AEMeasurable (fun ω => ‖Y i ω‖ₑ) prob := (hm i).eNorm
  have ht : ∫⁻ ω, ∑' d, ‖Y d ω‖ₑ ∂prob < ∞ := by
    rw [lintegral_tsum hme]
    exact lt_of_le_of_lt (tsum_le_tsum fun i =>
      (eLpNorm_one_eq_lintegral_eNorm (hm i)).symm.le.trans (h i)) hs
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hme) ht.ne] with ω hω
  exact (ENNReal.tsum_coe_ne_top_iff_summable_coe (f := fun d => ‖Y d ω‖₊)).mp hω.ne

variable (z : ℂ) {ξ : ℝ}

private theorem mesh_tail (ξ : ℝ) {R : ℝ} (hr : 0 < R) (hz : ‖z‖ ≤ R/2)
    (d N : ℕ) (hN : 1 ≤ N) :
    eLpNorm (fun ω => meshTrace N z ξ ω -
      ∑ q ∈ range d, z^q * meshCoeff N q ξ ω) 1 prob ≤
        ENNReal.ofReal (4*(1 + Real.exp (5*meshRadius R ξ^2+meshRadius R ξ^4))*(1/2:ℝ)^d) := by
  let Y := fun q ω => z^q * meshCoeff N q ξ ω
  have hi (q) : Integrable (Y q) prob := (meshCoeff_integrable hN q ξ).const_mul _
  have he (ω) : meshTrace N z ξ ω - ∑ q ∈ range d, z^q * meshCoeff N q ξ ω =
      ∑ q ∈ range (2*N+1), Y (q+d) ω := by
    rw [sub_eq_iff_eq_add',← show ∑ q ∈ range d, Y q ω = _ from rfl]
    simp_rw [add_comm _ d]
    rw [← sum_range_add,meshTrace_eq_sum]
    exact sum_subset (range_mono (by omega)) (fun i _ hi => by
      rw [meshCoeff_eq_zero _ _ _ _ (by rw [mem_range] at hi; omega),mul_zero])
  simp_rw [he]
  have hsum := integrable_finsetSum (range (2*N+1)) (fun i _ => hi (i+d))
  rw [eLpNorm_one_eq_lintegral_eNorm hsum.1,← ofReal_integral_norm_eq_lintegral_eNorm hsum]
  apply ENNReal.ofReal_le_ofReal
  refine (integral_mono hsum.norm (integrable_finsetSum _ (fun i _ => (hi (i+d)).norm))
    (fun _ => norm_sum_le ..)).trans ?_
  rw [integral_finsetSum _ (fun i _ => (hi (i+d)).norm)]
  let c := 2*(1+Real.exp (5*meshRadius R ξ^2+meshRadius R ξ^4))
  have hc : 0 ≤ c := by unfold c; positivity
  have hterm (i : ℕ) (_ : i ∈ range (2*N+1)) :
      (∫ ω, ‖Y (i+d) ω‖ ∂prob) ≤ (c*(1/2:ℝ)^d) * (1/2:ℝ)^i := by
    simp only [Y,norm_mul,norm_pow,integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (meshCoeff_bound _ hN ξ R hr) (by positivity)).trans ?_
    change ‖z‖^(i+d)*(c/R^(i+d)) ≤ _
    rw [mul_div_left_comm,← div_pow,mul_assoc c ((1/2:ℝ)^d),← pow_add,add_comm d]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      ((div_le_iff₀ hr).mpr (by linarith)) _) hc
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left (c * (1/2)^d)
  refine (sum_le_sum hterm).trans ((hg.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq ?_)
  rw [hg.tsum_eq]
  unfold c
  ring

theorem series_hasSum (ξ : ℝ) :
    ∀ᵐ ω ∂prob, HasSum (fun q => z^q * X q ξ ω) (tr z ξ ω) := by
  let Y := fun d ω => tr z ξ ω - ∑ q ∈ range d, z^q * X q ξ ω
  let F := fun d (k : ℕ) ω => meshTrace (2^k) z ξ ω - ∑ q ∈ range d, z^q * meshCoeff (2^k) q ξ ω
  have hm (d) : AEStronglyMeasurable (Y d) prob := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [Y,tr,G,Matrix.trace,Matrix.diag_apply,X,coeff]
    fun_prop
  have hf (d k) : AEStronglyMeasurable (F d k) prob := by
    refine Measurable.aestronglyMeasurable ?_
    simp only [F,meshTrace,mesh,Matrix.trace,Matrix.diag_apply,meshCoeff]
    fun_prop
  have ht (d) : ∀ᵐ ω ∂prob, Tendsto (fun k => F d k ω) atTop (𝓝 (Y d ω)) := by
    filter_upwards [meshTrace_ae z ξ,ae_all_iff.mpr fun q => meshCoeff_ae q ξ] with ω h h'
    exact h.sub (tendsto_finsetSum _ fun i _ => (h' i).const_mul _)
  let R := 2*(‖z‖+1)
  have hr : 0 < R := by unfold R; positivity
  have hz : ‖z‖ ≤ R/2 := by unfold R; linarith
  have hb (d) := Lp.eLpNorm_le_of_ae_tendsto (f := F d)
    (p := 1) (Eventually.of_forall fun k => mesh_tail z ξ hr hz d (2^k) (one_le_pow₀ (by decide)))
    (hf d) (hm d) (ht d)
  filter_upwards [summable_ae hm hb] with ω hω
  have he : Tendsto (fun d => ∑ q ∈ range d, z^q * X q ξ ω) atTop (𝓝 (tr z ξ ω)) := by
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (by simp_rw [norm_sub_rev (∑ q ∈ range _, _)]; exact hω.tendsto_atTop_zero)
  have hs : Summable (fun d => ‖z^d * X d ξ ω‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => ?_) (hω.add (hω.comp_injective Nat.succ_injective))
    have h : z^i * X i ξ ω = Y i ω - Y (i+1) ω := by
      unfold Y
      rw [sum_range_succ]
      abel
    rw [h]
    exact norm_sub_le ..
  exact (tendsto_nhds_unique hs.of_norm.hasSum.tendsto_sum_nat he) ▸ hs.of_norm.hasSum

theorem series_eq (ξ : ℝ) : series z ξ =ᵐ[prob] tr z ξ :=
  (series_hasSum z ξ).mono fun _ h => h.tsum_eq

end Hubbard.TraceSystem
