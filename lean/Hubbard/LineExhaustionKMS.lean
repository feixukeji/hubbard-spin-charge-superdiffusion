module

public import Hubbard.LineExhaustion
public import Hubbard.LineDuhamelLimit
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Linarith

/-!
# The KMS strip and Duhamel product for exhausting Hamiltonians

For a local time-dependent observable, agreement of generators on growing
intervals gives convergence on every compact subset of complex time.
For two quasi-local observables the boundary estimates suffice on the
whole closed KMS strip, locally uniformly up to both edges.
-/

@[expose] public section
noncomputable section
open Filter Topology NormedSpace MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

variable (p : Model) (S : ℕ → Finset ℤ) (X Y : Family)

def exhaustCorrelation (n : ℕ) (z : ℂ) : ℂ :=
  expect p n (S n) (Y n * conj p (Complex.I * z) n (S n) (X n))

theorem differentiable_exhaustCorrelation (n : ℕ) :
    Differentiable ℂ (exhaustCorrelation p S X Y n) := by
  let K := H p n (S n)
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

theorem norm_exhaustCorrelation_le (n : ℕ) (z : ℂ) :
    ‖exhaustCorrelation p S X Y n z‖ ≤ ‖Y n‖ * ‖conj p (Complex.I * z) n (S n) (X n)‖ :=
  (norm_expect_le p n (S n) _).trans (norm_mul_le _ _)

theorem exhaustCorrelation_strip (n : ℕ) :
    KMSStrip p.β
      (fun t => expect p n (S n) (Y n * conj p (Complex.I * t) n (S n) (X n)))
      (fun t => expect p n (S n) (conj p (Complex.I * t) n (S n) (X n) * Y n))
      (exhaustCorrelation p S X Y n) where
  continuous := (differentiable_exhaustCorrelation p S X Y n).continuous.continuousOn
  holomorphic := (differentiable_exhaustCorrelation p S X Y n).differentiableOn
  bounded := by
    have h : Continuous (fun s : ℝ => conj p (-(s : ℂ)) n (S n) (X n)) :=
      (continuous_conj p n (S n) _).comp Complex.continuous_ofReal.neg
    obtain ⟨M, hm⟩ := isCompact_Icc (a := (0:ℝ)) (b := p.β)
      |>.exists_bound_of_continuousOn h.continuousOn
    refine ⟨‖Y n‖ * M, fun z hz => (norm_exhaustCorrelation_le p S X Y n z).trans ?_⟩
    have he : Complex.I * z = Complex.I * z.re + -(z.im : ℂ) := by
      conv => lhs; rw [← z.re_add_im]
      rw [mul_add, mul_left_comm, Complex.I_mul_I, mul_neg_one]
    rw [he, ← conj_compose, norm_conj_real p n _ _ _ (H_self p _ _)]
    exact mul_le_mul_of_nonneg_left (hm z.im hz) (norm_nonneg _)
  lower _ := rfl
  upper t := by
    have he : Complex.I * (t + p.β * Complex.I) = -(p.β : ℂ) + Complex.I * t := by
      rw [mul_add, mul_left_comm, Complex.I_mul_I, mul_neg_one, add_comm]
    rw [exhaustCorrelation, he, ← conj_compose, conj_imaginaryEvolve]
    exact (Thermal.gibbs_kms _ _ _ _).symm

theorem norm_exhaustCorrelation_strip (hβ : 0 < p.β) (n : ℕ) (z : ℂ)
    (hz : z ∈ closedStrip p.β) :
    ‖exhaustCorrelation p S X Y n z‖ ≤ ‖Y n‖ * ‖X n‖ := by
  refine (exhaustCorrelation_strip p S X Y n).norm_le hβ ?_ ?_ z hz
  · intro t
    refine (norm_exhaustCorrelation_le p S X Y n t).trans ?_
    rw [norm_conj_real p n _ _ _ (H_self p _ _)]
  · intro t
    exact (norm_expect_le p n (S n) _).trans ((norm_mul_le _ _).trans
      (by rw [norm_conj_real p n _ _ _ (H_self p _ _), mul_comm]))

theorem dist_exhaustCorrelation_le (A : Family) (hβ : 0 < p.β) (n : ℕ) (z : ℂ)
    (hz : z ∈ closedStrip p.β) :
    dist (exhaustCorrelation p S X Y n z) (exhaustCorrelation p S A Y n z) ≤
      ‖Y n‖ * ‖X n - A n‖ := by
  rw [dist_eq_norm]
  simpa only [exhaustCorrelation, Pi.sub_apply, conj_sub, mul_sub, expect_sub] using
    norm_exhaustCorrelation_strip p S (X-A) Y hβ n z hz

variable {S X Y}

theorem Local.exhaustCorrelation_limit (hx : Local X) (hy : Quasi Y) (hs : Exhausts S) :
    TendstoLocallyUniformly (exhaustCorrelation p S X Y) (correlation p X Y) atTop := by
  refine locally_uniform_of_entire (differentiable_exhaustCorrelation p S X Y) ?_ ?_
  · intro T
    obtain ⟨m, hm⟩ := hx
    obtain ⟨B, hB, hb⟩ := hy.bounded
    refine ⟨B * (localBound p m X T + 1), mul_pos hB
      (add_pos_of_nonneg_of_pos (localBound_nonneg ..) zero_lt_one), ?_⟩
    filter_upwards [eventually_ge_atTop m, hb] with n hn h z hz
    exact (norm_exhaustCorrelation_le p S X Y n z).trans
      (mul_le_mul h ((hm.selected_le p hn _ (T := T) (by simpa using hz)).trans
        (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) hB.le)
  · intro z
    have ht := (hy.mul (hx.act_quasi p (Complex.I*z))).exhaustion_limit p hs
    rw [state_ofQuasi] at ht
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨B, hB, hb⟩ := hy.bounded
    filter_upwards [hb,hx.exhaustion_dynamics p hs ‖Complex.I*z‖ (show 0 < ε/2/B by positivity),
      Metric.tendsto_nhds.mp ht (ε/2) (by positivity)] with n hn hd hlim
    refine (dist_triangle _ (expect p n (S n) ((Y * act p (Complex.I*z) X) n)) _).trans_lt ?_
    apply lt_of_lt_of_le (add_lt_add _ hlim) (show ε/2+ε/2 ≤ ε by linarith)
    rw [dist_eq_norm, exhaustCorrelation, Pi.mul_apply]
    refine (norm_expect_sub_le p n (S n) _ _).trans_lt ?_
    rw [← mul_sub]
    refine (norm_mul_le _ _).trans_lt ?_
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
    rw [mul_comm]
    exact (lt_div_iff₀ hB).mp (hd _ le_rfl)

theorem Quasi.exhaustCorrelation_uniform (hx : Quasi X) (hβ : 0 < p.β)
    (hy : Quasi Y) (hs : Exhausts S) {K : Set ℂ} (hk : IsCompact K) (hs' : K ⊆ closedStrip p.β) :
    TendstoUniformlyOn (exhaustCorrelation p S X Y) (correlation p X Y) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨M,hM,hm⟩ := hy.bounded
  obtain ⟨A,ha,h⟩ := hx (ε/6/M) (by positivity)
  have hb := tendstoLocallyUniformly_iff_forall_isCompact.mp (ha.correlation_limit p hy) K hk
  have he := tendstoLocallyUniformly_iff_forall_isCompact.mp
    (ha.exhaustCorrelation_limit p hy hs) K hk
  filter_upwards [hm,h,Metric.tendstoUniformlyOn_iff.mp hb (ε/6) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp he (ε/6) (by positivity),
    Metric.tendstoUniformlyOn_iff.mp (hx.uniform_correlation p hβ hy hk hs')
      (ε/6) (by positivity)] with n hmn hn hb' he' hx' z hz
  have h₁ := (dist_boxCorrelation_le p hβ X A Y n z (hs' hz)).trans
    (mul_le_mul hmn hn (norm_nonneg _) hM.le)
  have h₂ := (dist_exhaustCorrelation_le p S X Y A hβ n z (hs' hz)).trans
    (mul_le_mul hmn hn (norm_nonneg _) hM.le)
  rw [mul_div_cancel₀ _ hM.ne'] at h₁ h₂
  rw [dist_comm] at h₂
  have h₃ := hb' z hz
  rw [dist_comm] at h₃
  have h₄ := dist_triangle4 (correlation p X Y z) (boxCorrelation p X Y n z)
    (boxCorrelation p A Y n z) (correlation p A Y z)
  refine (dist_triangle4 _ (correlation p A Y z) (exhaustCorrelation p S A Y n z) _).trans_lt ?_
  linarith [he' z hz,hx' z hz]

theorem Quasi.exhaustCorrelation_limit (hx : Quasi X) (hβ : 0 < p.β)
    (hy : Quasi Y) (hs : Exhausts S) :
    TendstoLocallyUniformlyOn (exhaustCorrelation p S X Y) (correlation p X Y)
      atTop (closedStrip p.β) := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z _
  refine ⟨Metric.closedBall z 1 ∩ closedStrip p.β,
    inter_mem (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z zero_lt_one))
      self_mem_nhdsWithin,hx.exhaustCorrelation_uniform p hβ hy hs ?_ Set.inter_subset_right⟩
  exact (isCompact_closedBall z 1).inter_right (isClosed_Icc.preimage Complex.continuous_im)

def exhaustDuhamel (S : ℕ → Finset ℤ) (X Y : Family) (t : ℝ) (n : ℕ) : ℂ :=
  let K := H p n (S n)
  Thermal.duhamel p.β K (Thermal.evolve t K (X n)) (Y n)

theorem exhaustDuhamel_eq (t : ℝ) (n : ℕ) :
    exhaustDuhamel p S X Y t n = (p.β : ℂ)⁻¹ *
      ∫ u in (0:ℝ)..p.β, exhaustCorrelation p S X Y n (t + u * Complex.I) := by
  simp only [exhaustDuhamel, Thermal.duhamel]
  apply congrArg ((p.β:ℂ)⁻¹ * ·)
  apply intervalIntegral.integral_congr
  intro u _
  have he : Complex.I * (t + u * Complex.I) = -(u : ℂ) + Complex.I * t := by
    rw [mul_add, mul_left_comm, Complex.I_mul_I, mul_neg_one, add_comm]
  dsimp only
  rw [exhaustCorrelation,he,← conj_compose,conj_imaginaryEvolve,conj_evolve]
  rfl

theorem Quasi.exhaustDuhamel_limit (hx : Quasi X) (hβ : 0 < p.β)
    (hy : Quasi Y) (hs : Exhausts S) (t : ℝ) :
    Tendsto (exhaustDuhamel p S X Y t) atTop
      (𝓝 ((p.β : ℂ)⁻¹ * ∫ u in (0:ℝ)..p.β, correlation p X Y (t + u * Complex.I))) := by
  let g := fun u : ℝ => (t:ℂ) + u * Complex.I
  have hg : Continuous g := by unfold g; fun_prop
  have hk := (isCompact_uIcc (a := 0) (b := p.β)).image hg
  have hsub : g '' Set.uIcc 0 p.β ⊆ closedStrip p.β := by
    rintro z ⟨u,hu,rfl⟩
    rw [Set.uIcc_of_le hβ.le] at hu
    simpa [g,closedStrip] using hu
  have hu := hx.exhaustCorrelation_uniform p hβ hy hs hk hsub
  have hf : TendstoUniformlyOn (fun n u => exhaustCorrelation p S X Y n (g u))
      (fun u => correlation p X Y (g u)) atTop (Set.uIcc 0 p.β) := by
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n hn u hu'
    exact hn _ ⟨u,hu',rfl⟩
  have hi := hf.tendsto_intervalIntegral_of_continuousOn (μ := volume)
    (Eventually.of_forall fun n =>
      ((differentiable_exhaustCorrelation p S X Y n).continuous.comp hg).continuousOn)
  exact (hi.const_mul _).congr fun n => (exhaustDuhamel_eq p t n).symm

end Hubbard.Line
