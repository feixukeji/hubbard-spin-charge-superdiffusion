module

public import Hubbard.LineRealization
public import Hubbard.LineSeamKMS
public import Hubbard.LineStateKMS
public import Hubbard.RingDuhamel

/-!
# Physical finite matrices for each element of the completed infinite chain

Both boundary conditions and both parities of the physical length converge
to the same KMS correlation. The limiting function on the closed strip
is independent of the particular quasi-local representatives.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line

variable (p : Model) (periodic : Bool) {X Y : Family}

theorem Quasi.lengthCorrelation_uniform (hx : Quasi X) (hβ : 0 < p.β)
    (hy : Quasi Y) (hi : InteriorRead X) (hj : InteriorRead Y)
    {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ closedStrip p.β) :
    TendstoUniformlyOn (lengthCorrelation p periodic X Y) (correlation p X Y) atTop K := by
  have he : ∀ᶠ n in atTop, IsSeam p (evenEnd p periodic n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    cases periodic
    · exact evenOpenSeam_isSeam p hn
    · exact evenSeam_isSeam p hn
  have ho : ∀ᶠ n in atTop, IsSeam p (oddEnd periodic n) := by
    apply Eventually.of_forall
    intro n
    cases periodic
    · exact zero_isSeam p n
    · exact oddSeam_isSeam p n
  have h₁ := hx.seamCorrelation_uniform p hβ hy he hk hs
  have h₂ := hx.seamCorrelation_uniform p hβ hy ho hk hs
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp (((((Metric.tendstoUniformlyOn_iff.mp h₁ ε hε).and
    (Metric.tendstoUniformlyOn_iff.mp h₂ ε hε)).and hi).and
      hj).and (eventually_gt_atTop 0))
  filter_upwards [eventually_ge_atTop (2*N)] with L hL
  let m := L/2
  obtain ⟨⟨⟨⟨he',ho'⟩,hx'⟩,hy'⟩,hm⟩ := hN m (by unfold m; omega)
  rcases (show L = 2*m ∨ L = 2*m+1 by unfold m; omega) with h|h
  · rw [h, lengthCorrelation_even p periodic hm hx' hy']
    exact he'
  · rw [h, lengthCorrelation_odd]
    exact ho'


theorem Quasi.lengthCorrelation_limit (hx : Quasi X) (hβ : 0 < p.β)
    (hy : Quasi Y) (hi : InteriorRead X) (hj : InteriorRead Y) :
    TendstoLocallyUniformlyOn (lengthCorrelation p periodic X Y) (correlation p X Y)
      atTop (closedStrip p.β) := by
  apply tendstoLocallyUniformlyOn_of_forall_exists_nhds
  intro z _
  refine ⟨Metric.closedBall z 1 ∩ closedStrip p.β,
    inter_mem (nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z zero_lt_one))
      self_mem_nhdsWithin,hx.lengthCorrelation_uniform p periodic hβ hy hi hj
        ?_ Set.inter_subset_right⟩
  exact (isCompact_closedBall z 1).inter_right (isClosed_Icc.preimage Complex.continuous_im)

theorem Quasi.lengthDuhamel_limit (hx : Quasi X) (hβ : 0 < p.β)
    (hy : Quasi Y) (hi : InteriorRead X) (hj : InteriorRead Y) (t : ℝ) :
    Tendsto (lengthDuhamel p periodic X Y t) atTop
      (𝓝 ((p.β : ℂ)⁻¹ * ∫ u in (0:ℝ)..p.β, correlation p X Y (t + u * Complex.I))) := by
  let g := fun u : ℝ => (t:ℂ) + u * Complex.I
  have hg : Continuous g := by unfold g; fun_prop
  have hk := (isCompact_uIcc (a := 0) (b := p.β)).image hg
  have hsub : g '' Set.uIcc 0 p.β ⊆ closedStrip p.β := by
    rintro z ⟨u,hu,rfl⟩
    rw [Set.uIcc_of_le hβ.le] at hu
    simpa [g,closedStrip] using hu
  have hu := hx.lengthCorrelation_uniform p periodic hβ hy hi hj hk hsub
  have hf : TendstoUniformlyOn (fun n u => lengthCorrelation p periodic X Y n (g u))
      (fun u => correlation p X Y (g u)) atTop (Set.uIcc 0 p.β) := by
    rw [Metric.tendstoUniformlyOn_iff] at hu ⊢
    intro ε hε
    filter_upwards [hu ε hε] with n hn u hu'
    exact hn _ ⟨u,hu',rfl⟩
  have hInt := hf.tendsto_intervalIntegral_of_continuousOn (μ := volume)
    (Eventually.of_forall fun n =>
      ((differentiable_lengthCorrelation p periodic X Y n).continuous.comp hg).continuousOn)
  exact (hInt.const_mul _).congr fun n => (lengthDuhamel_eq p periodic X Y t n).symm


/-- The correlation on the completed algebra, defined by finite matrices. -/
def physicalCorrelation (A B : ChainAlg) : ℂ → ℂ := correlation p (realize A) (realize B)

theorem physicalCorrelation_kms (hβ : 0 < p.β) (A B : ChainAlg) :
    KMSStrip p.β (fun t => state p (B * flow p t A))
      (fun t => state p (flow p t A * B)) (physicalCorrelation p A B) := by
  have h := (realize_quasi A).kms p hβ (realize_quasi B)
  have e (t : ℝ) : ofQuasi ((realize_quasi A).act_real p t) = flow p t A := by
    exact (flow_ofQuasi p t (realize_quasi A)).symm.trans
      (congrArg (flow p t) (ofQuasi_realize A))
  refine ⟨h.continuous,h.holomorphic,h.bounded,fun t => ?_,fun t => ?_⟩
  · rw [physicalCorrelation,h.lower]
    have h₁ := state_ofQuasi p ((realize_quasi B).mul ((realize_quasi A).act_real p t))
    rw [ofQuasi_mul (realize_quasi B) ((realize_quasi A).act_real p t), ofQuasi_realize, e] at h₁
    exact h₁.symm
  · rw [physicalCorrelation,h.upper]
    have h₂ := state_ofQuasi p (((realize_quasi A).act_real p t).mul (realize_quasi B))
    rw [ofQuasi_mul ((realize_quasi A).act_real p t) (realize_quasi B), ofQuasi_realize, e] at h₂
    exact h₂.symm

theorem correlation_eq_physical (hβ : 0 < p.β) (hx : Quasi X) (hy : Quasi Y) :
    Set.EqOn (correlation p X Y) (physicalCorrelation p (ofQuasi hx) (ofQuasi hy))
      (closedStrip p.β) := by
  intro z hz
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine ((hx.kms p hβ hy).sub (physicalCorrelation_kms p hβ (ofQuasi hx)
    (ofQuasi hy))).norm_le hβ ?_ ?_ z hz
  · intro t
    simp only [Pi.sub_apply,flow_ofQuasi,← ofQuasi_mul,state_ofQuasi,sub_self,norm_zero,le_refl]
  · intro t
    simp only [Pi.sub_apply,flow_ofQuasi,← ofQuasi_mul,state_ofQuasi,sub_self,norm_zero,le_refl]

theorem physicalCorrelation_limit (hβ : 0 < p.β) (A B : ChainAlg) :
    TendstoLocallyUniformlyOn (lengthCorrelation p periodic (realize A) (realize B))
      (physicalCorrelation p A B) atTop (closedStrip p.β) :=
  (realize_quasi A).lengthCorrelation_limit p periodic hβ (realize_quasi B)
    (realize_interior A) (realize_interior B)

theorem physicalCorr_real_limit (hβ : 0 < p.β) (A B : ChainAlg) (t : ℝ) :
    Tendsto (fun L => Thermal.corr p.β t (lengthH p periodic L) (physicalRead B L)
      (physicalRead A L)) atTop (𝓝 (state p (B * flow p t A))) := by
  have hz : (t:ℂ) ∈ closedStrip p.β := by simp [closedStrip,hβ.le]
  have h := (physicalCorrelation_limit p periodic hβ A B).tendsto_at hz
  rw [(physicalCorrelation_kms p hβ A B).lower] at h
  exact h.congr fun L => lengthCorrelation_real p periodic _ _ L t

theorem physicalDuhamel_limit (hβ : 0 < p.β) (A B : ChainAlg) (t : ℝ) :
    Tendsto (fun L => Thermal.duhamel p.β (lengthH p periodic L)
      (Thermal.evolve t (lengthH p periodic L) (physicalRead A L)) (physicalRead B L)) atTop
      (𝓝 ((p.β : ℂ)⁻¹ * ∫ u in (0:ℝ)..p.β, physicalCorrelation p A B (t + u * Complex.I))) :=
  (realize_quasi A).lengthDuhamel_limit p periodic hβ (realize_quasi B)
    (realize_interior A) (realize_interior B) t

end Hubbard.Line
