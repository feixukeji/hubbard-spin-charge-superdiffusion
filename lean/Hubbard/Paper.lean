module

public import Hubbard.Statement
public import Hubbard.PhysicalTransport
public import Hubbard.LineYangianDuhamelLimit
public import Hubbard.LineManyOrdinary
public import Hubbard.LineManyMixed
public import Hubbard.FiniteContact
public import Hubbard.LineContact
public import Hubbard.LineContactBulk
public import Hubbard.LineLongitudinal
public import Hubbard.RingTests
public import Hubbard.PaperFour
public import Hubbard.OverlapCharge
public import Hubbard.LineManyReal
public import Hubbard.SectorEnsembles
public import Hubbard.TraceRealFlow

/-!
# Transport results for the finite-matrix definitions

The identifications below separate the order of the limits from the estimates.
All the physical parameters, including the choice of channel, are explicit.
-/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
namespace Hubbard.Paper
open Line

variable (p : Model) (q : Channel)

theorem density_limit (x : ℤ) (t : ℝ) :
    Tendsto (finiteDensity p q x t) atTop (𝓝 (lineCorr p q x t)) :=
  (local_limit p q).tendsto x t

theorem current_limit (x : ℤ) (t : ℝ) :
    Tendsto (finiteCurrent p q x t) atTop (𝓝 (currentCorr p q x t)) := by
  rw [currentCorr_omega]
  refine (((currentAt_local q 0).quasi.mul
    ((currentAt_local q x).quasi.act_real p t)).tendsto p).congr fun n => ?_
  rw [finite,expect,H_full,Pi.mul_apply,act_evolve]
  rfl

theorem C_eq : C p q = lineCorr p q :=
  funext fun x => funext fun t => (density_limit p q x t).limUnder_eq

theorem JJ_eq : JJ p q = currentCorr p q :=
  funext fun x => funext fun t => (current_limit p q x t).limUnder_eq

theorem CJ_eq : CJ p q = totalCorr p q := by
  funext t
  rw [CJ,JJ_eq]
  rfl

theorem E_eq : E p q = tD (lineDiffusion p q) := by
  funext t
  rw [E,C_eq]
  exact (moment_sum p q t).tsum_eq

theorem D_eq : D p q = lineDiffusion p q := by
  funext t
  rw [D,E_eq,tD]
  by_cases ht : t = 0
  · rw [ht,zero_mul,zero_div,(line_motion p q).zero]
  · exact mul_div_cancel_left₀ _ ht

theorem spectrum_unique : ∃! μ, Spectrum p q μ := by
  unfold Spectrum
  rw [CJ_eq]
  exact (totalCorr_positive p q).bochner_unique_even (continuous_totalCorr p q)

theorem ν_eq : ν p q = (currentBochner p q).measure := by
  refine (spectrum_unique p q).unique (Classical.epsilon_spec (spectrum_unique p q).exists)
    ⟨(currentBochner p q).finite,currentBochner_even p q,?_⟩
  rw [CJ_eq]
  exact (currentBochner p q).correlation_representation

theorem σ_eq (hβ : 0 < p.β) (a : ℝ) :
    σ p q a = regularConductivity p.β a (currentBochner p q).measure := by
  funext ε
  rw [regularConductivity_eq_integral hβ,σ,σreg,ν_eq]
  rfl

theorem axis_iff : OnAxis p q ↔ SymmetryLine p q := by cases q <;> rfl

theorem χ_eq (hf : OnAxis p q) : χ p q = susceptibility p q := by
  rw [χ,C_eq,(((axis_iff p q).mp hf).density_sum 0).tsum_eq,Complex.ofReal_re]

theorem χth_eq (hf : OnAxis p q) (a : ℝ) :
    χth p q a = thermalSusceptibility p q a := by
  rw [χth,χ_eq p q hf]
  rfl

theorem limits (hf : OnAxis p q) : Limits p q := by
  refine ⟨?_,?_,?_,?_,?_,spectrum_unique p q,Classical.epsilon_spec (spectrum_unique p q).exists,
    ?_,?_,?_⟩
  · rw [C_eq]; exact density_limit p q
  · rw [JJ_eq]; exact current_limit p q
  · rw [C_eq,E_eq]; exact moment_sum p q
  · rw [C_eq,χ_eq p q hf]; exact ((axis_iff p q).mp hf).density_sum
  · rw [JJ_eq,CJ_eq]; exact fun t => (summable_currentCorr_re p q t).hasSum
  · rw [χ_eq p q hf]; exact susceptibility_pos p q
  · rw [D_eq]; exact (line_motion p q).zero
  · rw [E_eq,D_eq]; exact fun _ => rfl

theorem equilibrium (hβ : 0 < p.β) : InfiniteVolumeFacts p q := infiniteVolume p q hβ

/-! ## The numbered estimates -/

theorem overlap (hβ : 0 < p.β) (hU : p.U ≠ 0) (hf : OnAxis p q) :
    ThermalOverlap p q := by
  have hb : 0 < (Overlap.spinSide p q).β := by cases q <;> exact hβ
  have hh : (Overlap.spinSide p q).h = 0 := by cases q <;> exact hf
  have hu : (Overlap.spinSide p q).U ≠ 0 := by
    cases q
    · exact hU
    · exact neg_ne_zero.mpr hU
  obtain ⟨b,h₁,h₂,h₃,h⟩ := Line.Overlap.overlap _ hb hh hu
  refine ⟨b,h₁,h₂,h₃,fun θ hc ho hz => ?_⟩
  obtain ⟨hx,hy,hz'⟩ := h θ hc ho hz
  have he := (hx.prodMk_nhds hz').congr (fun r => (Overlap.products_sum p q θ r hβ).tsum_eq.symm)
  exact ⟨he,hy.congr fun r => congrArg (fun a : ℂ × ℝ => a.1.re)
    (Overlap.products_sum p q θ r hβ).tsum_eq.symm⟩

theorem momentum (hβ : 0 < p.β) (hU : p.U ≠ 0) (hh : p.h = 0) : Momentum p :=
  axis_momentum_bound p hβ.le hh hU

theorem four_point (hh : p.h = 0) : FourPoint p :=
  ⟨cutFraction,cutFraction_pos,four p hh⟩

theorem many (hh : p.h = 0) : OrdinaryWords p ∧ MixedWords p :=
  ⟨fun _ _ hK hc => Line.Many.ordinary_real p hh hK hc,
    fun _ _ _ _ hM hK hc => Line.Many.mixed_real p hh hM hK hc⟩

theorem split {ι A : Type*} [LinearOrder ι] [Ring A] [Algebra ℂ A] [StarRing A]
    {c : ι → Spin → A} (hc : CAR c) (U : ℝ) : Split c U :=
  fun _ _ _ _ => AuxPhysical.T_split hc U

theorem moments (hβ : 0 < p.β) (hU : p.U ≠ 0) (hh : p.h = 0) (ι : Type*) :
    Moments p ι := by
  obtain ⟨C,hC,h⟩ := mom (ι := ι) p hβ hU hh
  refine ⟨C,hC,?_⟩
  intro N s z w ha n inst hn
  obtain ⟨hs,_,_,_,h₁,h₂,h₃⟩ := h N s z w ha n hn
  exact ⟨hs,h₁,h₂,h₃⟩

theorem classical_bound : ClassicalTests := classical_tests

theorem polynomial_approximation : PolynomialApproximation := by
  obtain ⟨C,hC,h⟩ := polybound
  refine ⟨C,hC,fun r hr => ?_⟩
  obtain ⟨n,P,hP⟩ := h r hr
  exact ⟨n,P.length,TraceBudget.z P,TraceBudget.q P,hP⟩

/-! ## Local thermodynamic limits under projection and normalization -/

theorem zero_projection (hβ : 0 < p.β) (s c : Bool)
    (hh : s = true → p.h = 0) (hμ : c = true → p.μ = 0) :
    Ensemble p (fun n => Sector.zeroProjection s c (2*n)) :=
  Sector.zeroProjection_ensemble p hβ s c hh hμ

theorem positive_projection (hβ : 0 < p.β) (hh : p.h = 0) (hμ : p.μ = 0) :
    Ensemble p (fun n => Sector.positiveProjection q (2*n)) :=
  Sector.positiveProjection_ensemble p hβ q hh hμ

theorem normalization (hβ : 0 < p.β) (hf : OnAxis p q) (a : ℝ) :
    Tendsto (fun L : ℕ => openVariance p q L / L) atTop (𝓝 (χ p q)) ∧
    HasDerivAt (fun f => limUnder atTop (fun n => middleMeanField p q a n f)) (χth p q a) 0 ∧
    HasDerivAt (fun f => limUnder atTop (fun L => averageMeanField p q a L f)) (χth p q a) 0 ∧
    (∀ ε : ℝ, 0 < ε → kuboResponse p q a ε 0 = σ p q a ε + 2*drude p q a/ε) ∧
    (∀ T : ℝ, 0 < T → 0 ≤ D p q T / (2*χ p q) - triangularRatio p q T ∧
      D p q T / (2*χ p q) - triangularRatio p q T ≤ triangularConstant p q / T) ∧
    p.β * totalDuhamel p q 0 = (state p (bond annihilate 0 1)).re / 4 ∧
    Tendsto (fun L : ℕ => (p.β : ℂ) * Chain.currentDuhamel L q p.β p.U p.μ p.h / L)
      atTop (𝓝 ((1/4 : ℂ) * state p (bond annihilate 0 1))) := by
  rw [χth_eq p q hf,χ_eq p q hf,D_eq,σ_eq p q hβ]
  refine ⟨openVariance_limit p q,middleField_infinite_derivative p q a,
    averageField_infinite_derivative p q a,?_,fun _ ht => triangular_compare p q hβ ht,
    totalDuhamel_contact p q hβ,currentDuhamel_contact_limit p q hβ⟩
  intro ε hε
  rw [kuboResponse_zero p q hβ a hε,drude,ν_eq]
  ring

def occupation (L : ℕ) (s : Spin) : Chain.Space L :=
  ∑ i : Fin L, num Fock.annihilator i s

/-- Extensive versions of the signed densities in §6.3. -/
theorem density_units (L : ℕ) :
    (2:ℂ) • openDensity .spin L = occupation L .up - occupation L .down ∧
    (-2:ℂ) • openDensity .charge L = (L:ℂ) • (1 : Chain.Space L) -
      (occupation L .up + occupation L .down) := by
  have hc : (L:ℂ) • (1 : Chain.Space L) = ∑ _ : Fin L, (1 : Chain.Space L) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  rw [hc]
  simp only [occupation,openDensity,density,spinZ,charge,Finset.smul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  constructor <;> refine Finset.sum_congr rfl fun _ _ => ?_ <;> module

variable (hβ : 0 < p.β) (hU : p.U ≠ 0) (hf : OnAxis p q)
include hβ hU hf

theorem averages : Averages p q := by
  have h := ((axis_iff p q).mp hf).transport hβ hU (one_ne_zero : (1:ℝ) ≠ 0)
  simp only [Averages,Emax,Dmax,E_eq,D_eq]
  exact ⟨h.power_bounds.averages,h.power_bounds.exponent⟩

theorem sparse : Sparse p q := by
  have h := ((axis_iff p q).mp hf).transport hβ hU (one_ne_zero : (1:ℝ) ≠ 0)
  intro ε hε hε'
  obtain ⟨K,hK,hb⟩ := h.power_bounds.exceptional ε hε hε'
  refine ⟨K,hK,?_⟩
  rw [exceptional,D_eq]
  filter_upwards [hb] with T ht
  exact (measure_mono (Set.inter_subset_inter_right _ Set.Ioc_subset_Icc_self)).trans ht

theorem response : Response p q := by
  have H {a : ℝ} (ha : a ≠ 0) := ((axis_iff p q).mp hf).transport hβ hU ha
  have hz : ν p q {0} = 0 := by
    rw [ν_eq]
    exact (H (one_ne_zero : (1:ℝ) ≠ 0)).no_drude_atom
  refine ⟨hz,fun a ha => ⟨?_,?_,?_,?_⟩⟩
  · rw [drude,measureReal_def,hz,ENNReal.toReal_zero,mul_zero]
  · rw [χth_eq p q hf]; exact thermalSusceptibility_pos p q hβ ha
  · rw [σ_eq p q hβ]; exact (H ha).conductivity_lower
  · unfold einstein
    rw [σ_eq p q hβ,χth_eq p q hf]
    exact (H ha).einstein_divergence

theorem gaps : Gaps p q := by
  have h := (((axis_iff p q).mp hf).transport hβ hU (one_ne_zero : (1:ℝ) ≠ 0)).criterion
  simp only [Gaps,exceptional,Emax,Dmax,E_eq,D_eq]
  refine ⟨fun _ _ he _ hd => h.products.bad_interval he hd,?_,?_,
    fun _ _ he he' hd hd' => h.products.window he he' hd hd',
    fun _ _ ha ha' ht => h.larger_exponent ha ha' ht⟩
  · intro ε _ _
    obtain ⟨d,hd,e,he,hb⟩ := h.products.bad_large ε
    refine ⟨min d e,lt_min hd he,?_⟩
    filter_upwards [hb] with t ht ht'
    have ht₀ : 0 < t := ht'.1
    obtain ⟨h₁,h₂⟩ := ht (tD_lt_of_bad ht').le
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans h₁,
      (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans h₂⟩
  · intro ε δ he he' hd hd'
    filter_upwards [h.products.gap he he' hd hd'] with S hs hS
    exact (hs hS.2).1

theorem no_finite_time_limit (l : ℝ) :
    ¬ Tendsto (fun t => D p q t / (2 * χ p q)) atTop (𝓝 l) := by
  have h := ((axis_iff p q).mp hf).transport hβ hU (one_ne_zero : (1:ℝ) ≠ 0)
  rw [D_eq,χ_eq p q hf]
  intro ht
  have hu := ht.eventually (gt_mem_nhds (show l < l+1 by linarith))
  apply triangular_unbounded p q hβ h.criterion (l+1)
  filter_upwards [hu,eventually_gt_atTop (0:ℝ)] with t h₁ h₂
  exact (sub_nonneg.mp (triangular_compare p q hβ h₂).1).trans h₁.le

/-- The direct linear lower bound and the power saving in §5. -/
theorem transport :
    Limits p q ∧ Averages p q ∧ Sparse p q ∧ Response p q ∧ Gaps p q ∧
    (∃ c > (0:ℝ), ∃ K > (0:ℝ), ∃ γ > (0:ℝ), ∀ᶠ t in atTop,
      c*t ≤ E p q t ∧ E p q t ≤ K*t^(2-γ)) := by
  refine ⟨limits p q hf,averages p q hβ hU hf,sparse p q hβ hU hf,response p q hβ hU hf,
    gaps p q hβ hU hf,?_⟩
  rw [E_eq,← secondMoment_eq]
  exact (((axis_iff p q).mp hf).dynamics hβ hU).1

/-- The all-time estimate uses a fixed model-dependent first dyadic scale. -/
theorem point : Point p q := by
  obtain ⟨c,hc,hl⟩ := RingTest.physical_point p hβ hU q hf
  obtain ⟨_,_,K,hK,γ,hγ,hu⟩ := (transport p q hβ hU hf).2.2.2.2.2
  refine ⟨c,hc,K,hK,γ,hγ,?_⟩
  filter_upwards [hl,hu] with t ht ht'
  exact ⟨by rw [E_eq]; exact ht,ht'.2⟩

theorem diffusion_tendsto : Tendsto (D p q) atTop atTop := by
  obtain ⟨c,hc,_,_,_,_,hl⟩ := point p q hβ hU hf
  have ht := Real.tendsto_log_atTop
  have h := (ht.comp (ht.comp ht)).const_mul_atTop hc
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [hl,h.eventually_ge_atTop A,eventually_gt_atTop (0:ℝ)] with t he ha hp
  rw [D,le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right ha hp.le).trans
    ((by simp only [Function.comp_apply]; exact le_of_eq (by ring) :
      c * (Real.log ∘ Real.log ∘ Real.log) t * t ≤
        c * t * Real.log (Real.log (Real.log t))).trans he.1)

theorem ratio_tendsto : Tendsto (fun t => D p q t / (2*χ p q)) atTop atTop := by
  have hc : 0 < χ p q := by rw [χ_eq p q hf]; exact susceptibility_pos p q
  exact (diffusion_tendsto p q hβ hU hf).atTop_div_const (by positivity)

theorem triangular_limit : Tendsto (triangularRatio p q) atTop atTop := by
  have hd := diffusion_tendsto p q hβ hU hf
  rw [D_eq] at hd
  exact triangular_tendsto p q hβ hd

theorem joint_bounds : JointBounds p q := by
  obtain ⟨c,hc,K,hK,γ,hγ,h⟩ := point p q hβ hU hf
  obtain ⟨d,hd,ha⟩ := (averages p q hβ hU hf).1
  refine ⟨min c d,lt_min hc hd,K,hK,γ,hγ,?_⟩
  have hl := Real.tendsto_log_atTop
  filter_upwards [h,ha,eventually_ge_atTop (0:ℝ),
    (hl.comp (hl.comp hl)).eventually_ge_atTop 0] with t he hv ht hlog
  refine ⟨(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (min_le_left ..) ht) hlog).trans he.1,he.2,?_,hv.2.1,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.rpow_nonneg ht _)).trans hv.1
  · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.rpow_nonneg ht _)).trans hv.2.2.1
  · exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Real.rpow_nonneg ht _)).trans hv.2.2.2

/-- Theorem 1.1. Both channels use the thermodynamic limit at each fixed time. -/
theorem theorem11 : Theorem11 p q :=
  ⟨limits p q hf,joint_bounds p q hβ hU hf,(averages p q hβ hU hf).2,sparse p q hβ hU hf,
   response p q hβ hU hf,ratio_tendsto p q hβ hU hf⟩

omit hf in
theorem spin (hh : p.h = 0) : Theorem11 p .spin :=
  theorem11 p .spin hβ hU hh

omit hf in
theorem charge (hμ : p.μ = 0) : Theorem11 p .charge :=
  theorem11 p .charge hβ hU hμ

omit hf in
theorem both (hh : p.h = 0) (hμ : p.μ = 0) : Theorem11 p .spin ∧ Theorem11 p .charge :=
  ⟨spin p hβ hU hh,charge p hβ hU hμ⟩

/-- The physical Drude test with a rectangular time window. -/
theorem cesaro_current :
    Tendsto (fun T => 1/T * ∫ t in (0:ℝ)..T, CJ p q t) atTop (𝓝 0) := by
  have hb := (((axis_iff p q).mp hf).dynamics hβ hU).2.2.1
  rw [secondMoment_eq] at hb
  have ht := hb.sqrt.const_mul ‖lineCurrent p q 0‖
  rw [Real.sqrt_zero,mul_zero] at ht
  rw [CJ_eq,← lineCurrent_correlation]
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have he : (∫ t in (0:ℝ)..T, Hubbard.correlation (lineCurrent p q) t) =
      inner ℝ (lineCurrent p q 0) (integrated (lineCurrent p q) T) := by
    exact (innerSL ℝ (lineCurrent p q 0)).intervalIntegral_comp_comm
      ((lineCurrent_orbit p q).continuous.intervalIntegrable 0 T)
  rw [he,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/T),← integrated_norm_sq,
    Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq hT.le]
  exact (mul_le_mul_of_nonneg_left (norm_inner_le_norm (𝕜 := ℝ) _ _) (by positivity)).trans_eq
    (by ring)

theorem time_limits : TimeLimits p q :=
  ⟨diffusion_tendsto p q hβ hU hf,triangular_limit p q hβ hU hf,
   (((axis_iff p q).mp hf).transport hβ hU (one_ne_zero : (1:ℝ) ≠ 0)).unweighted_no_limit hβ,
   cesaro_current p q hβ hU hf⟩

theorem ballistic_zero : Tendsto (fun t => E p q t / t^2) atTop (𝓝 0) := by
  rw [E_eq,← secondMoment_eq]
  exact (((axis_iff p q).mp hf).dynamics hβ hU).2.2.1

theorem abel_error (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |σ p q a ε - p.β * a^2 / 2 * abel (D p q) ε| ≤
      kuboErrorConstant p.β a (ν p q) * ε := by
  have h := (normalization p q hβ hf a).2.2.2.1 ε hε
  have hz : drude p q a = 0 := by
    rw [drude,measureReal_def,(response p q hβ hU hf).1,ENNReal.toReal_zero,mul_zero]
  rw [hz,mul_zero,zero_div,add_zero] at h
  rw [← h,D_eq,ν_eq]
  exact kuboResponse_error p q hβ a hε

theorem low_frequency (a : ℝ) (ha : a ≠ 0) :
    (∀ K δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r < δ ∧ K*r < (σreg p q a).real (Set.Icc (-r) r)) ∧
    (∀ (f : ℝ → ℝ) (l : ℝ), Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 l) →
      ¬ ∀ᶠ r in 𝓝[>] (0:ℝ), (σreg p q a).real (Set.Icc (-r) r) =
        ∫ x in Set.Icc (-r) r, f x) := by
  have h := ((axis_iff p q).mp hf).transport hβ hU ha
  rw [σreg,ν_eq]
  exact ⟨h.mass_lower hβ,h.no_finite_density hβ⟩

/-- In particular the Einstein limit cannot be a product of two finite
carrier factors. This assertion makes no identification of Bethe states. -/
theorem no_finite_product (a : ℝ) (ha : a ≠ 0) (c carrier : ℝ) :
    ¬ Tendsto (einstein p q a) (𝓝[>] (0:ℝ)) (𝓝 (c * carrier)) := by
  have h := ((response p q hβ hU hf).2 a ha).2.2.2
  intro hl
  obtain ⟨_,hu,hd⟩ := ((hl.eventually (gt_mem_nhds (show c * carrier < c * carrier + 1 by linarith))).and
    (h.eventually_ge_atTop (c * carrier + 1))).exists
  exact not_lt_of_ge hd hu

end Hubbard.Paper
