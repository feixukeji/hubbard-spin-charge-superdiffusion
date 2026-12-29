module

public import Hubbard.TraceGauge
public import Hubbard.TracePerturb
public import Hubbard.TraceTranslation
public import Hubbard.TraceSplitLawLimit

/-!
# Joint law of the gauge-corrected Brownian solution and the endpoint

On every positive mesh the longitudinal endpoint is the same random
variable `m` almost surely. Thus one change of measure on the original
path space implements the translation on all meshes. The dyadic L²
perturbation limit on the left and absolute continuity on the right
give the limiting joint law.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open scoped Matrix.Norms.L2Operator ENNReal
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica TraceNodes

namespace Gauge

def tilt (d : ℝ) : Measure Ω :=
  prob.withDensity fun ω => ENNReal.ofReal (Real.exp (d * m ω - d^2 / 2))

theorem tilt_ac (d : ℝ) : tilt d ≪ prob := withDensity_absolutelyContinuous _ _

theorem endpoint_eq_m (N : ℕ) (hN : 1 ≤ N) :
    ∀ᵐ ω ∂prob, endpoint N (fun i => inc N i ω) = m ω := by
  filter_upwards [B_zero_ae 2,W_ae_eq_B 2 1] with ω h₀ h₁
  rw [endpoint_inc N hN,h₀,sub_zero,m,h₁]

/-- Under the endpoint tilt, the unmodified increments have the
translated grid law. -/
theorem tilted_inc_law (d : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    HasLaw (fun ω i => inc N i ω) ((gridLaw N).map (translateGrid N d)) (tilt d) := by
  let X := fun (ω : Ω) i => inc N i ω
  let f := fun x => ENNReal.ofReal (Real.exp (d * endpoint N x - d^2/2))
  have hx : Measurable X := measurable_pi_iff.mpr (measurable_inc N)
  have hf : Measurable f := by unfold f; fun_prop
  have he : tilt d = prob.withDensity (fun ω => f (X ω)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [endpoint_eq_m N hN] with ω hω
    simp only [f,X,hω]
  have hl : prob.map X = gridLaw N := (inc_joint_law N).map_eq
  refine ⟨hx.aemeasurable,?_⟩
  rw [he,map_translateGrid N hN]
  change (prob.withDensity (fun ω => f (X ω))).map X = (gridLaw N).withDensity f
  ext s hs
  rw [Measure.map_apply hx hs,withDensity_apply _ (hx hs),withDensity_apply _ hs,← hl,
    setLIntegral_map hs hf hx]

instance tilt_probability (d : ℝ) : IsProbabilityMeasure (tilt d) := by
  let _ : IsProbabilityMeasure ((gridLaw 1).map (translateGrid 1 d)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_translateGrid 1 d).aemeasurable).mpr
      inferInstance
  exact (tilted_inc_law d 1 le_rfl).isProbabilityMeasure

private def read (A : AuxSplit.Mat ℂ) (V : Fin 3 → AuxSplit.Mat ℂ) (N : ℕ)
    (x : Split.Grid N) := (List.ofFn fun i => step A V N (x i)).prod

@[fun_prop] private theorem measurable_read (A : AuxSplit.Mat ℂ)
    (V : Fin 3 → AuxSplit.Mat ℂ) (N : ℕ) : Measurable (read A V N) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp_rw [read,matrix_prod_paths]
  refine Finset.measurable_fun_sum _ fun p _ => Measurable.mul ?_ measurable_const
  exact Finset.measurable_fun_prod _ fun k _ =>
    (measurable_affine _ _ _ _).comp (measurable_pi_apply k)

theorem mesh_law (z : ℂ) (d θ : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    IdentDistrib
      (fun ω => (E (gaugeD z d θ N) (gaugeV z θ N) N ω, m ω))
      (fun ω => (mesh N z 0 ω * rot θ, m ω - d)) prob (tilt d) := by
  let L := fun x : Split.Grid N => (read (gaugeD z d θ N) (gaugeV z θ N) N x, endpoint N x)
  let R := fun x : Split.Grid N =>
    (read (spectralD z 0) (spectralV z) N x * rot θ, endpoint N x - d)
  have hL : Measurable L := (measurable_read _ _ N).prodMk (measurable_endpoint N)
  have hR : Measurable R := ((measurable_read _ _ N).mul measurable_const).prodMk
    ((measurable_endpoint N).sub measurable_const)
  have hlaw : HasLaw (fun ω i => inc N i ω) (gridLaw N) prob := inc_joint_law N
  have ht : HasLaw (translateGrid N d) ((gridLaw N).map (translateGrid N d)) (gridLaw N) :=
    ⟨(measurable_translateGrid N d).aemeasurable,rfl⟩
  have h₁ := (hlaw.identDistrib HasLaw.id).comp hL
  have h₂ : IdentDistrib L (R ∘ translateGrid N d) (gridLaw N) (gridLaw N) := by
    simp only [R,Function.comp_def,endpoint_translateGrid N hN,add_sub_cancel_right]
    exact gauge_law z d θ N hN
  have h₃ := (ht.identDistrib (tilted_inc_law d N hN)).comp hR
  have h := (h₁.trans h₂).trans h₃
  refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans
    (h.trans (IdentDistrib.of_ae_eq h.symm.aemeasurable_fst ?_))
  · filter_upwards [endpoint_eq_m N hN] with ω hω
    exact Prod.ext rfl hω
  · filter_upwards [(tilt_ac d).ae_le (endpoint_eq_m N hN)] with ω hω
    exact Prod.ext rfl (congrArg (· - d) hω)

theorem drift_target (r ξ : ℝ) :
    spectralD (target r) 0 + (2*r*ξ) • spectralV (target r) 2 +
      (-2*r^2*ξ) • Line.Insertion.e .z = spectralD (target r) ξ := by
  have he : ((2*r*ξ:ℝ):ℂ) * target r + ((-2*r^2*ξ:ℝ):ℂ) =
      (target r)^2 * (ξ:ℂ) := by
    rw [target]
    push_cast
    ring_nf
    simp [Complex.I_sq]
  rw [spectralD,spectralD,driftBlock,driftBlock,Complex.ofReal_zero,zero_smul,add_zero,
    spectralV,show axis 2 = .z from rfl,← Complex.coe_smul,← Complex.coe_smul,
    smul_smul ((2*r*ξ:ℝ):ℂ),add_assoc,← add_smul,he,smul_add,← smul_smul]

end Gauge

/-- The marked joint law, with the shift removed from the endpoint on
the tilted side. No restriction on `r` or `ξ` is needed. -/
theorem gauge_limit_law (r ξ : ℝ) :
    IdentDistrib (fun ω => (G (target r) ξ ω, m ω))
      (fun ω => (G (target r) 0 ω * rot (-2*r^2*ξ), m ω - 2*r*ξ))
      prob (Gauge.tilt (2*r*ξ)) := by
  let z := target r
  let d := 2*r*ξ
  let θ := -2*r^2*ξ
  let U := fun (k : ℕ) => E (gaugeD z d θ (2^k)) (gaugeV z θ (2^k)) (2^k)
  have hp := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  have hd : Tendsto (gaugeD z d θ) atTop (𝓝 (spectralD z ξ)) := by
    have h := tendsto_gaugeD (target r) (2*r*ξ) (-2*r^2*ξ)
    rw [Gauge.drift_target] at h
    exact h
  have hl : TendstoInMeasure prob U atTop (G z ξ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
      (perturbed_E_L2 (hd.comp hp) ((tendsto_gaugeV z θ).comp hp)).1
  obtain ⟨ns,hns,hs⟩ := hl.exists_seq_tendsto_ae
  refine Split.identDistrib_of_ae_limits
    (fun k => Gauge.mesh_law z d θ (2^ns k) (one_le_pow₀ (by decide)))
    ((measurable_solution _ _).prodMk (measurable_W 2 1)).aemeasurable
    (((measurable_solution _ _).mul measurable_const).prodMk
      ((measurable_W 2 1).sub measurable_const)).aemeasurable ?_ ?_
  · exact hs.mono fun _ h => h.prodMk_nhds tendsto_const_nhds
  · filter_upwards [(Gauge.tilt_ac d).ae_le
      (ae_tendsto_solution (spectralD z 0) (spectralV z))] with ω hω
    have h : Tendsto (fun k : ℕ => mesh (2^k) z 0 ω) atTop (𝓝 (G z 0 ω)) :=
      tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hω i j
    exact ((h.comp hns.tendsto_atTop).mul_const (rot θ)).prodMk_nhds tendsto_const_nhds

end Hubbard.TraceSystem
