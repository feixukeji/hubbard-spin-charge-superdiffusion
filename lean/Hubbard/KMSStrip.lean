module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Linarith

/-!
# Analytic limits and the KMS strip

Schwarz's lemma gives a common modulus of continuity near each point from
eventual uniform bounds on disks. The horizontal Phragmén–Lindelöf principle
then controls a bounded holomorphic function on the strip by its two boundary
values. These arguments do not assume an analytic continuation of a
quasi-local observable.
-/

@[expose] public section
noncomputable section

open Filter Topology Metric

namespace Hubbard.Line

/-- A locally bounded sequence of entire functions converging pointwise
converges locally uniformly. Only bounds on the tails of the sequence matter. -/
theorem locally_uniform_of_entire {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hd : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ T : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ ≤ T → ‖F n z‖ ≤ M)
    (ht : ∀ z, Tendsto (fun n => F n z) atTop (𝓝 (f z))) :
    TendstoLocallyUniformly F f atTop := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε z
  obtain ⟨M, hM, h⟩ := hb (‖z‖ + 1)
  have hLip : ∀ᶠ n in atTop, ∀ w ∈ ball z 1, dist (F n w) (F n z) ≤ 2*M * dist w z := by
    filter_upwards [h] with n hn w hw
    have hmaps : Set.MapsTo (F n) (ball z 1) (closedBall (F n z) (2*M)) := by
      intro u hu
      have hu' : ‖u‖ ≤ ‖z‖ + 1 := by
        rw [mem_ball, dist_eq_norm_sub] at hu
        linarith [norm_le_norm_sub_add u z]
      rw [mem_closedBall, two_mul]
      exact (dist_le_norm_add_norm _ _).trans (add_le_add (hn u hu') (hn z (by linarith)))
    simpa using Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd n).differentiableOn hmaps hw
  refine ⟨ball z (min 1 (ε/3 / (2*M))), ball_mem_nhds _ (by positivity), ?_⟩
  filter_upwards [hLip, Metric.tendsto_nhds.mp (ht z) (ε/3) (by positivity)] with n hn hn' w hw
  obtain ⟨hw₁, hw₂⟩ := lt_min_iff.mp (mem_ball.mp hw)
  have hlt : 2*M * dist w z < ε/3 := by
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < 2*M)).mp hw₂
  have hf : dist (f w) (f z) ≤ 2*M * dist w z :=
    le_of_tendsto ((ht w).dist (ht z)) (hLip.mono fun _ h' => h' w hw₁)
  rw [dist_comm] at hn'
  have hnw := hn w hw₁
  rw [dist_comm] at hnw
  exact (dist_triangle4 _ (f z) (F n z) _).trans_lt (by linarith)

def openStrip (β : ℝ) : Set ℂ := Complex.im ⁻¹' Set.Ioo 0 β

def closedStrip (β : ℝ) : Set ℂ := Complex.im ⁻¹' Set.Icc 0 β

/-- The usual two-boundary KMS condition, with the bound on the whole strip. -/
structure KMSStrip (β : ℝ) (lo hi : ℝ → ℂ) (f : ℂ → ℂ) : Prop where
  continuous : ContinuousOn f (closedStrip β)
  holomorphic : DifferentiableOn ℂ f (openStrip β)
  bounded : ∃ C : ℝ, ∀ z ∈ closedStrip β, ‖f z‖ ≤ C
  lower : ∀ t : ℝ, f t = lo t
  upper : ∀ t : ℝ, f (t + β * Complex.I) = hi t

namespace KMSStrip
variable {β : ℝ} {lo hi lo' hi' : ℝ → ℂ} {f g : ℂ → ℂ}

theorem sub (hf : KMSStrip β lo hi f) (hg : KMSStrip β lo' hi' g) :
    KMSStrip β (lo - lo') (hi - hi') (f - g) where
  continuous := hf.continuous.sub hg.continuous
  holomorphic := hf.holomorphic.sub hg.holomorphic
  bounded := by
    obtain ⟨C, hc⟩ := hf.bounded
    obtain ⟨D, hd⟩ := hg.bounded
    exact ⟨C+D, fun z hz => (norm_sub_le _ _).trans (add_le_add (hc z hz) (hd z hz))⟩
  lower t := by simp only [Pi.sub_apply, hf.lower, hg.lower]
  upper t := by simp only [Pi.sub_apply, hf.upper, hg.upper]

theorem norm_le (hf : KMSStrip β lo hi f) (hβ : 0 < β) {C : ℝ}
    (hl : ∀ t, ‖lo t‖ ≤ C) (hu : ∀ t, ‖hi t‖ ≤ C)
    (z : ℂ) (hz : z ∈ closedStrip β) : ‖f z‖ ≤ C := by
  have hd : DiffContOnCl ℂ f (Complex.im ⁻¹' Set.Ioo 0 β) :=
    ⟨hf.holomorphic, hf.continuous.mono (closure_minimal
      (Set.preimage_mono Set.Ioo_subset_Icc_self) (isClosed_Icc.preimage Complex.continuous_im))⟩
  refine PhragmenLindelof.horizontal_strip hd ?_ ?_ ?_ hz.1 hz.2
  · obtain ⟨M, hm⟩ := hf.bounded
    refine ⟨0, div_pos Real.pi_pos (by simpa), 0, Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩⟩
    have he : ∀ᶠ w : ℂ in 𝓟 (openStrip β), w ∈ openStrip β :=
      eventually_mem_set.mpr (Filter.mem_principal_self _)
    filter_upwards [he.filter_mono inf_le_right] with w hw
    simpa using hm w ⟨hw.1.le, hw.2.le⟩
  · intro w hw
    have e : (w.re : ℂ) = w := by simpa [hw] using w.re_add_im
    simpa only [← hf.lower, e] using hl w.re
  · intro w hw
    have e : (w.re : ℂ) + β * Complex.I = w := by simpa [hw] using w.re_add_im
    simpa only [← hf.upper, e] using hu w.re

/-- Uniform approximation of both KMS boundary values suffices for a
bounded holomorphic extension, by applying the strip bound to differences. -/
theorem limit (hβ : 0 < β) {L U : ℕ → ℝ → ℂ} {F : ℕ → ℂ → ℂ}
    (hF : ∀ n, KMSStrip β (L n) (U n) (F n))
    (hl : TendstoUniformly L lo atTop) (hu : TendstoUniformly U hi atTop) :
    ∃ f : ℂ → ℂ, KMSStrip β lo hi f ∧ TendstoUniformlyOn F f atTop (closedStrip β) := by
  have hc : UniformCauchySeqOn F atTop (closedStrip β) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hn⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hl (ε/4) (by positivity)).and
       (Metric.tendstoUniformly_iff.mp hu (ε/4) (by positivity)))
    refine ⟨N, ?_⟩
    intro m hm n hn' z hz
    rw [dist_eq_norm_sub]
    apply lt_of_le_of_lt _ (show ε/2 < ε by linarith)
    refine ((hF m).sub (hF n)).norm_le hβ ?_ ?_ z hz
    · intro t
      rw [Pi.sub_apply, ← dist_eq_norm_sub]
      have hmt := (hn m hm).1 t
      rw [dist_comm] at hmt
      exact (dist_triangle _ (lo t) _).trans (by linarith [(hn n hn').1 t])
    · intro t
      rw [Pi.sub_apply, ← dist_eq_norm_sub]
      have hmt := (hn m hm).2 t
      rw [dist_comm] at hmt
      exact (dist_triangle _ (hi t) _).trans (by linarith [(hn n hn').2 t])
  let f := fun z => limUnder atTop (fun n => F n z)
  have ht : TendstoUniformlyOn F f atTop (closedStrip β) :=
    hc.tendstoUniformlyOn_of_tendsto fun z hz =>
      (show CauchySeq (fun n => F n z) from hc.cauchy_map hz).tendsto_limUnder
  have hs : openStrip β ⊆ closedStrip β := Set.preimage_mono Set.Ioo_subset_Icc_self
  refine ⟨f, ⟨ht.continuousOn (Eventually.of_forall (fun n => (hF n).continuous)).frequently,
    (ht.mono hs).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n => (hF n).holomorphic)
      (isOpen_Ioo.preimage Complex.continuous_im), ?_, ?_, ?_⟩, ht⟩
  · obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one).exists
    obtain ⟨M, hm⟩ := (hF n).bounded
    refine ⟨1+M, fun z hz => (norm_le_norm_sub_add _ (F n z)).trans
      (add_le_add ?_ (hm z hz))⟩
    rw [← dist_eq_norm_sub]
    exact (hn z hz).le
  · intro t
    have hm : (t : ℂ) ∈ closedStrip β := by simp [closedStrip, hβ.le]
    exact tendsto_nhds_unique (ht.tendsto_at hm)
      ((hl.tendsto_at t).congr' (Eventually.of_forall fun n => ((hF n).lower t).symm))
  · intro t
    have hm : (t : ℂ) + β * Complex.I ∈ closedStrip β := by simp [closedStrip, hβ.le]
    exact tendsto_nhds_unique (ht.tendsto_at hm)
      ((hu.tendsto_at t).congr' (Eventually.of_forall fun n => ((hF n).upper t).symm))

end KMSStrip
end Hubbard.Line

