module

public import Hubbard.LineFieldLimit
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Differentiating the thermodynamic density

Both the central-site and the spatially averaged responses converge
uniformly on every compact field interval. Differentiation commutes
with the thermodynamic limit. This proves the susceptibility identity
for the infinite Gibbs state at every real field, in particular at zero.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Hubbard.Line

variable (p : Model) (q : Channel) (a : ℝ) {l r : ℝ}

theorem middleMeanField_derivative (n : ℕ) (f : ℝ) :
    HasDerivAt (middleMeanField p q a n)
      (p.β * a^2 * openRow (p.fieldShift q a f) q (middleSite n)) f :=
  fieldMean_derivativeAt p q a _ f

theorem averageMeanField_derivative (L : ℕ) (f : ℝ) :
    HasDerivAt (averageMeanField p q a L)
      (p.β * a^2 * (openVariance (p.fieldShift q a f) q L / L)) f :=
  averageField_derivativeAt p q a L f

/-- The derivative of the central density converges uniformly, including
for even-length open chains with the prescribed choice of central site. -/
theorem middleField_uniform (hlr : l ≤ r) :
    TendstoUniformlyOn (fun n => deriv (middleMeanField p q a n))
      (fun f => thermalSusceptibility (p.fieldShift q a f) q a) atTop (Set.Icc l r) := by
  obtain ⟨m, hm⟩ := field_rate_max p q a isCompact_Icc (Set.nonempty_Icc.mpr hlr)
  have ht := ((rowError_tendsto m).comp edgeDist_middleSite).const_mul |p.β * a^2|
  rw [mul_zero] at ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn f hf
  rw [Real.dist_eq, abs_sub_comm, (middleMeanField_derivative p q a n f).deriv,
    thermalSusceptibility, Model.fieldShift_beta, ← mul_sub, abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((openRow_bound _ q _).trans (rowError_mono (hm f hf) _)) (abs_nonneg _)) hn

/-- The derivatives of the means per site have the same uniform limit. -/
theorem averageField_uniform (hlr : l ≤ r) :
    TendstoUniformlyOn (fun L => deriv (averageMeanField p q a L))
      (fun f => thermalSusceptibility (p.fieldShift q a f) q a) atTop (Set.Icc l r) := by
  obtain ⟨m, hm⟩ := field_rate_max p q a isCompact_Icc (Set.nonempty_Icc.mpr hlr)
  have ht := (((rowError_tendsto m).cesaro_smul).const_mul 2).const_mul |p.β * a^2|
  rw [mul_zero, mul_zero] at ht
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventually_gt_atTop (0:ℕ)] with L hL hp f hf
  have hp' : 0 < (L:ℝ) := by exact_mod_cast hp
  rw [Real.dist_eq, abs_sub_comm, (averageMeanField_derivative p q a L f).deriv,
    thermalSusceptibility, Model.fieldShift_beta, ← mul_sub, abs_mul]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hL
  rw [div_sub' hp'.ne', abs_div, abs_of_pos hp', smul_eq_mul]
  apply (div_le_div_of_nonneg_right (openVariance_bound_of_rate (hm f hf) q L) hp'.le).trans
  exact le_of_eq (by ring)

/-- The derivative of the limiting Gibbs state density at *any* field. -/
theorem fieldDensity_hasDerivAt (f : ℝ) :
    HasDerivAt (fieldDensity p q a) (thermalSusceptibility (p.fieldShift q a f) q a) f := by
  have hu := (middleField_uniform p q a (show f-1 ≤ f+1 by linarith)).mono
    Set.Ioo_subset_Icc_self
  exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hu
    (Eventually.of_forall fun n x _ => (middleMeanField_derivative p q a n x).differentiableAt.hasDerivAt)
    (fun x _ => middleMeanField_limit p q a x) (show f ∈ Set.Ioo (f-1) (f+1) by
      constructor <;> linarith)

theorem fieldDensity_hasDerivAt_zero :
    HasDerivAt (fieldDensity p q a) (thermalSusceptibility p q a) 0 := by
  simpa only [Model.fieldShift_zero] using fieldDensity_hasDerivAt p q a 0

theorem fieldDensity_deriv (f : ℝ) :
    deriv (fieldDensity p q a) f = p.β * a^2 * susceptibility (p.fieldShift q a f) q := by
  rw [(fieldDensity_hasDerivAt p q a f).deriv, thermalSusceptibility, Model.fieldShift_beta]

/-- Both orders of taking the thermodynamic limit and differentiating
agree, for either of the two finite-chain measurements. -/
theorem fieldDensity_interchange (f : ℝ) :
    Tendsto (fun n => deriv (middleMeanField p q a n) f) atTop
      (𝓝 (deriv (fieldDensity p q a) f)) ∧
    Tendsto (fun L => deriv (averageMeanField p q a L) f) atTop
      (𝓝 (deriv (fieldDensity p q a) f)) := by
  rw [(fieldDensity_hasDerivAt p q a f).deriv]
  exact ⟨(middleField_uniform p q a (le_refl f)).tendsto_at ⟨le_rfl,le_rfl⟩,
    (averageField_uniform p q a (le_refl f)).tendsto_at ⟨le_rfl,le_rfl⟩⟩

theorem middleField_infinite_derivative :
    HasDerivAt (fun f => limUnder atTop (fun n => middleMeanField p q a n f))
      (thermalSusceptibility p q a) 0 := by
  simp_rw [(middleMeanField_limit p q a _).limUnder_eq]
  exact fieldDensity_hasDerivAt_zero p q a

theorem averageField_infinite_derivative :
    HasDerivAt (fun f => limUnder atTop (fun L => averageMeanField p q a L f))
      (thermalSusceptibility p q a) 0 := by
  simp_rw [(averageMeanField_limit p q a _).limUnder_eq]
  exact fieldDensity_hasDerivAt_zero p q a


theorem continuous_openExpect_field {L : ℕ} (X : Chain.Space L) :
    Continuous (fun f => openExpect (p.fieldShift q a f) X) := by
  apply continuous_iff_continuousAt.mpr
  intro f
  have hc : ContinuousAt
      (fun g => Thermal.gibbs (p.fieldShift q a f).β
        (fieldHamiltonian (p.fieldShift q a f) q a L g) X) (f-f) := by
    rw [sub_self]
    exact (field_gibbs_derivative (p.fieldShift q a f) q a X).continuousAt
  have hg := hc.comp (f := fun g => g-f) (continuousAt_id.sub continuousAt_const)
  simpa only [Function.comp_def, openExpect, fieldHamiltonian_eq, Model.fieldShift_add,
    add_sub_cancel, Model.fieldShift_beta] using hg

theorem continuous_middleMeanField_deriv (n : ℕ) :
    Continuous (deriv (middleMeanField p q a n)) := by
  rw [show deriv (middleMeanField p q a n) =
      fun f => p.β*a^2*openRow (p.fieldShift q a f) q (middleSite n) from
    funext fun f => (middleMeanField_derivative p q a n f).deriv]
  exact continuous_const.mul (Complex.continuous_re.comp
    ((continuous_openExpect_field p q a _).sub
      ((continuous_openExpect_field p q a _).mul (continuous_openExpect_field p q a _))))

theorem continuous_field_susceptibility :
    Continuous (fun f => thermalSusceptibility (p.fieldShift q a f) q a) := by
  rw [continuous_iff_continuousAt]
  intro f
  have hc := (middleField_uniform p q a (show f-1 ≤ f+1 by linarith)).continuousOn
    (Eventually.of_forall fun n => (continuous_middleMeanField_deriv p q a n).continuousOn).frequently
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

theorem fieldDensity_contDiff : ContDiff ℝ 1 (fieldDensity p q a) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun f => (fieldDensity_hasDerivAt p q a f).differentiableAt, ?_⟩
  rw [show deriv (fieldDensity p q a) =
      fun f => thermalSusceptibility (p.fieldShift q a f) q a from
    funext fun f => (fieldDensity_hasDerivAt p q a f).deriv]
  exact continuous_field_susceptibility p q a

theorem fieldDensity_strictMono (hβ : 0 < p.β) (ha : a ≠ 0) : StrictMono (fieldDensity p q a) := by
  apply strictMono_of_deriv_pos
  intro f
  rw [(fieldDensity_hasDerivAt p q a f).deriv]
  exact thermalSusceptibility_pos _ _ (by simpa only [Model.fieldShift_beta] using hβ) ha

end Hubbard.Line

