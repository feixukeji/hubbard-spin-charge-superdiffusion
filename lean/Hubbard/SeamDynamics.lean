module

public import Hubbard.RingEntire

/-!
# Entire local correlations with varying boundary conditions

The seam is allowed to vary with the volume. Its operator-norm effect
on a fixed observable tends uniformly to zero on bounded complex disks.
The same infinite state thus evaluates the infinite-time-orbit expression
for all of these exhaustions.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line

variable (p : Model) {B X Y : Family}

theorem Local.seamAct_approx (hx : Local X) (hb : ∀ᶠ n in atTop, IsSeam p (B n))
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ T → ‖seamAct p (B n) z (X n) - act p z X n‖ ≤ ε := by
  obtain ⟨m,hm⟩ := hx
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4:ℝ)⁻¹)
    (by norm_num) (by norm_num)).const_mul (seamMajorant p T 4 m * ‖X m‖)).const_mul 2
  rw [mul_zero, mul_zero] at ht
  obtain ⟨r,hr⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  filter_upwards [hb, eventually_ge_atTop (m+r+1)] with n hn hn' z hz
  have ha := seamAct_sub_le p hn (zero_isSeam p n) (hm.mem n (by omega)) hn' hz
    (show (1:ℝ) ≤ 4 by norm_num)
  rw [seamAct_zero, ← hm.norm_eq le_rfl (by omega : m ≤ n)] at ha
  exact ha.trans hr.le

theorem Local.seamAct_quasi (hx : Local X) (hb : ∀ᶠ n in atTop, IsSeam p (B n)) (z : ℂ) :
    Quasi (fun n => seamAct p (B n) z (X n)) := by
  intro ε hε
  obtain ⟨A,ha,hA⟩ := hx.act_quasi p z (ε/2) (by positivity)
  refine ⟨A,ha,?_⟩
  filter_upwards [hA, hx.seamAct_approx p hb ‖z‖ (half_pos hε)] with n hn hn'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (act p z X n) _).trans
    ((add_le_add (hn' z le_rfl) hn).trans (add_halves ε).le)

theorem Local.seamAct_eq (hx : Local X) (hb : ∀ᶠ n in atTop, IsSeam p (B n)) (z : ℂ) :
    ofQuasi (hx.seamAct_quasi p hb z) = ofQuasi (hx.act_quasi p z) := by
  rw [← sub_eq_zero, ← ofQuasi_sub, ← norm_eq_zero]
  refine tendsto_nhds_unique (Quasi.tendsto_norm_ofQuasi _) ?_
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hx.seamAct_approx p hb ‖z‖ (half_pos hε)] with n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (hn z le_rfl).trans_lt (half_lt_self hε)

def seamCorrelation (B X Y : Family) (n : ℕ) (z : ℂ) :=
  Thermal.gibbs p.β (H p n (box n) + B n) (Y n * seamAct p (B n) (Complex.I * z) (X n))

theorem differentiable_seamCorrelation (B X Y : Family) (n : ℕ) :
    Differentiable ℂ (seamCorrelation p B X Y n) := by
  let K := H p n (box n) + B n
  let tr : Mat n →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    ((Matrix.traceLinearMap _ ℂ ℂ).comp (LinearMap.mul ℂ _ (Thermal.boltzmann p.β K)))
  have h : Differentiable ℂ (fun w : ℂ => exp (w • K)) :=
    fun w => (hasDerivAt_exp_smul_const K w).differentiableAt
  have hg : Differentiable ℂ (fun z : ℂ => Complex.I * z) :=
    (differentiable_const Complex.I).mul differentiable_id
  have he : Differentiable ℂ (fun z : ℂ => exp (-((Complex.I * z) • K))) := by
    simpa only [Function.comp_def, Pi.neg_apply, neg_smul] using h.comp hg.neg
  have hc : Differentiable ℂ (fun z : ℂ => Y n * (exp ((Complex.I*z) • K) * X n *
      exp (-((Complex.I*z) • K)))) :=
    (differentiable_const (Y n)).mul (((h.comp hg).mul_const _).mul he)
  exact (tr.differentiable.comp hc).div_const (Thermal.partition p.β K)

theorem Local.seamCorrelation_limit (hx : Local X) (hy : Quasi Y)
    (hb : ∀ᶠ n in atTop, IsSeam p (B n)) :
    TendstoLocallyUniformly (seamCorrelation p B X Y) (correlation p X Y) atTop := by
  refine locally_uniform_of_entire (differentiable_seamCorrelation p B X Y) ?_ ?_
  · intro T
    obtain ⟨M,hM,hm⟩ := hx.act_bounded p T
    obtain ⟨N,hN,hn⟩ := hy.bounded
    refine ⟨N * (1 + M), by positivity, ?_⟩
    filter_upwards [hb,hm,hn,hx.seamAct_approx p hb T zero_lt_one] with n hbn hmn hnn ha z hz
    have hz' : ‖Complex.I * z‖ ≤ T := by simpa using hz
    have hK : star (H p n (box n) + B n) = H p n (box n) + B n := by
      rw [star_add, H_self, hbn.self]
    refine (norm_trace_div_le (Thermal.boltzmann_posDef hK p.β) _).trans
      ((norm_mul_le _ _).trans (mul_le_mul hnn ?_ (norm_nonneg _) hN.le))
    exact (norm_le_norm_sub_add _ (act p (Complex.I * z) X n)).trans
      (add_le_add (ha _ hz') (hmn _ hz'))
  · intro z
    have h := (hy.mul (hx.seamAct_quasi p hb (Complex.I * z))).seam_tendsto p hb
    rw [ofQuasi_mul hy (hx.seamAct_quasi p hb _), hx.seamAct_eq p hb,
      ← ofQuasi_mul hy (hx.act_quasi p _), state_ofQuasi] at h
    exact h

end Hubbard.Line
