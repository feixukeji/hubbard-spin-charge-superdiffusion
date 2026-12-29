module

public import Hubbard.LineBoxKMS
public import Hubbard.LineLimit
import Mathlib.Tactic.Linarith

/-!
# Infinite-volume KMS correlations for quasi-local families

A local time-dependent observable gives an entire correlation by the complex
time locality bound. For a general quasi-local observable the matrix
correlations still converge uniformly on every compact subset of the closed
KMS strip. The strip estimate controls the error of a local approximation
uniformly in time, including on the two boundary lines.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line
variable (p : Model) {X Y : Family}

theorem Local.correlation_limit (hx : Local X) (hy : Quasi Y) :
    TendstoLocallyUniformly (boxCorrelation p X Y) (correlation p X Y) atTop := by
  refine locally_uniform_of_entire (differentiable_boxCorrelation p X Y) ?_
    (fun z => (hy.mul (hx.act_quasi p (Complex.I * z))).tendsto p)
  intro T
  obtain ⟨M, hM, hm⟩ := hx.act_bounded p T
  obtain ⟨N, hN, hn⟩ := hy.bounded
  refine ⟨N*M, mul_pos hN hM, ?_⟩
  filter_upwards [hm, hn] with n hmn hnn z hz
  exact (norm_boxCorrelation_le p X Y n z).trans
    (mul_le_mul hnn (hmn _ (by simpa using hz)) (norm_nonneg _) hN.le)

/-- No restriction on inverse temperature or on the complex time variable. -/
theorem Local.entire_correlation (hx : Local X) (hy : Quasi Y) :
    Differentiable ℂ (correlation p X Y) := by
  rw [← differentiableOn_univ]
  exact (hx.correlation_limit p hy).tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (differentiable_boxCorrelation p X Y n).differentiableOn)
    isOpen_univ

variable (hβ : 0 < p.β)
include hβ

theorem dist_boxCorrelation_le (X A Y : Family) (n : ℕ) (z : ℂ) (hz : z ∈ closedStrip p.β) :
    dist (boxCorrelation p X Y n z) (boxCorrelation p A Y n z) ≤ ‖Y n‖ * ‖X n - A n‖ := by
  have h := norm_boxCorrelation_strip p (X-A) Y hβ n z hz
  rw [dist_eq_norm_sub]
  simpa only [boxCorrelation, act_sub, mul_sub, finite, Pi.sub_apply, expect_sub] using h

/-- Full sequence, uniform up to the boundary on any compact set. The
quasi-locality of an arbitrary complex-time image is not required. -/
theorem Quasi.uniform_correlation (hx : Quasi X) (hy : Quasi Y) {K : Set ℂ}
    (hk : IsCompact K) (hs : K ⊆ closedStrip p.β) :
    TendstoUniformlyOn (boxCorrelation p X Y) (correlation p X Y) atTop K := by
  have hc : UniformCauchySeqOn (boxCorrelation p X Y) atTop K := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨M, hM, hm⟩ := hy.bounded
    obtain ⟨A, ha, h⟩ := hx (ε/5 / M) (by positivity)
    have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp (ha.correlation_limit p hy) K hk
    have he : ∀ᶠ n in atTop, ∀ z ∈ K, dist (boxCorrelation p X Y n z) (correlation p A Y z) ≤
        ε/5 + ε/5 := by
      filter_upwards [hm, h, Metric.tendstoUniformlyOn_iff.mp hu (ε/5) (by positivity)]
        with n hmn hn hn' z hz
      have hv := (dist_boxCorrelation_le p hβ X A Y n z (hs hz)).trans
        (mul_le_mul hmn hn (norm_nonneg _) hM.le)
      rw [mul_div_cancel₀ _ hM.ne'] at hv
      refine (dist_triangle _ (boxCorrelation p A Y n z) _).trans (add_le_add hv ?_)
      rw [dist_comm]
      exact (hn' z hz).le
    obtain ⟨N, hn⟩ := eventually_atTop.mp he
    refine ⟨N, fun m hm n hn' z hz => ?_⟩
    have h' := hn n hn' z hz
    rw [dist_comm] at h'
    exact (dist_triangle _ (correlation p A Y z) _).trans_lt (by linarith [hn m hm z hz])
  exact hc.tendstoUniformlyOn_of_tendsto fun z hz =>
    (show CauchySeq (fun n => boxCorrelation p X Y n z) from hc.cauchy_map hz).tendsto_limUnder

theorem Quasi.correlation_limit (hx : Quasi X) (hy : Quasi Y) :
    TendstoLocallyUniformlyOn (boxCorrelation p X Y) (correlation p X Y)
      atTop (closedStrip p.β) := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z _
  refine ⟨Metric.closedBall z 1 ∩ closedStrip p.β,
    inter_mem (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z zero_lt_one))
      self_mem_nhdsWithin, hx.uniform_correlation p hβ hy ?_ Set.inter_subset_right⟩
  exact (isCompact_closedBall z 1).inter_right (isClosed_Icc.preimage Complex.continuous_im)

theorem Quasi.norm_correlation_le (hx : Quasi X) (hy : Quasi Y)
    (z : ℂ) (hz : z ∈ closedStrip p.β) :
    ‖correlation p X Y z‖ ≤ ‖ofQuasi hy‖ * ‖ofQuasi hx‖ :=
  le_of_tendsto_of_tendsto ((hx.correlation_limit p hβ hy).tendsto_at hz).norm
    (hy.tendsto_norm_ofQuasi.mul hx.tendsto_norm_ofQuasi)
    (Eventually.of_forall fun n => norm_boxCorrelation_strip p X Y hβ n z hz)

/-- KMS for all quasi-local representatives. The interpolating function is
the actual limit of finite-volume Gibbs correlations. -/
theorem Quasi.kms (hx : Quasi X) (hy : Quasi Y) :
    KMSStrip p.β (fun t => omega p (Y * act p (Complex.I * t) X))
      (fun t => omega p (act p (Complex.I * t) X * Y)) (correlation p X Y) where
  continuous := (hx.correlation_limit p hβ hy).continuousOn (Eventually.of_forall
    (fun n => (differentiable_boxCorrelation p X Y n).continuous.continuousOn)).frequently
  holomorphic := ((hx.correlation_limit p hβ hy).mono
    (show openStrip p.β ⊆ closedStrip p.β from Set.preimage_mono Set.Ioo_subset_Icc_self)
    ).differentiableOn
      (Eventually.of_forall fun n => (differentiable_boxCorrelation p X Y n).differentiableOn)
      (isOpen_Ioo.preimage Complex.continuous_im)
  bounded := ⟨_, hx.norm_correlation_le p hβ hy⟩
  lower _ := rfl
  upper := omega_kms_boundary p X Y

end Hubbard.Line

