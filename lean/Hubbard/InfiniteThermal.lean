module

public import Hubbard.Profile
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

/-!
# Infinite-volume thermal inputs

These interfaces impose the order of limits in (1.2). Estimates are uniform
on each bounded time window. The concrete Hubbard witnesses are constructed
from finite open boxes in the line modules.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard

open Chain Thermal Fock

/-- A displacement whose absolute value fits in the box `[-n,n]`. -/
lemma localCorr_box_condition {x : ℤ} {n : ℕ} (hn : x.natAbs ≤ n) :
    -(n : ℤ) ≤ x ∧ x ≤ (n : ℤ) := by
  have habs : |x| ≤ (n : ℤ) := by
    rw [← Int.natCast_natAbs x]
    exact_mod_cast hn
  exact abs_le.mp habs

/-- For fixed displacement, the finite-box cutoff is eventually inactive. -/
lemma localCorr_eventually_in_box
    (q : Channel) (β U μ h : ℝ) (x : ℤ) (t : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ∃ z y : Fin (2*n+1),
        localCorr q β U μ h x t n =
          corr β t (H (2*n+1) U μ h)
            (density annihilator q z) (density annihilator q y) := by
  filter_upwards [eventually_ge_atTop x.natAbs] with n hn
  have hbox := localCorr_box_condition (x := x) (n := n) hn
  have hnonneg : 0 ≤ x + (n : ℤ) := by linarith [hbox.1]
  have hupper : x + (n : ℤ) < (2*n+1 : ℤ) := by linarith [hbox.2]
  have hcast : ((x+n).toNat : ℤ) = x + (n : ℤ) := by
    exact Int.toNat_of_nonneg hnonneg
  have hy : (x+n).toNat < 2*n+1 := by
    have hupper' : ((x+n).toNat : ℤ) < (2*n+1 : ℤ) := by
      simpa [hcast] using hupper
    exact_mod_cast hupper'
  refine ⟨⟨n, by omega⟩, ⟨(x+n).toNat, hy⟩, ?_⟩
  unfold localCorr
  rw [dite_eq_left hbox]

/-- A candidate infinite-chain correlation function with pointwise thermal limit. -/
structure LocalCorrelationLimit
    (q : Channel) (β U μ h : ℝ) (C : ℤ → ℝ → ℂ) : Prop where
  tendsto : ∀ x t, Tendsto (localCorr q β U μ h x t) atTop (𝓝 (C x t))

lemma LocalCorrelationLimit.unique
    {q : Channel} {β U μ h : ℝ} {C C' : ℤ → ℝ → ℂ}
    (hC : LocalCorrelationLimit q β U μ h C)
    (hC' : LocalCorrelationLimit q β U μ h C') : C = C' := by
  funext x t
  exact tendsto_nhds_unique (hC.tendsto x t) (hC'.tendsto x t)

lemma localCorrelationLimit_shiba
    {β U μ h : ℝ} {C : ℤ → ℝ → ℂ}
    (input : LocalCorrelationLimit .spin β U μ h C) :
    LocalCorrelationLimit .charge β (-U) h μ C := by
  refine ⟨?_⟩
  intro x t
  rw [← localCorr_shiba β U μ h x t]
  exact input.tendsto x t

/-- Strong all-time variant. The physical construction only uses bounded windows. -/
def ExponentialClustering
    (C : ℤ → ℝ → ℂ) (A ξ : ℝ) : Prop :=
  0 < A ∧ 0 < ξ ∧
    ∀ x t, ‖C x t - C x 0‖ ≤ A * Real.exp (-ξ * |(x : ℝ)|)

/-- Exponential clustering restricted to a bounded time window. -/
def ExponentialClusteringOn
    (C : ℤ → ℝ → ℂ) (T A ξ : ℝ) : Prop :=
  0 < A ∧ 0 < ξ ∧
    ∀ x t, |t| ≤ T → ‖C x t - C x 0‖ ≤ A * Real.exp (-ξ * |(x : ℝ)|)

/-- The amplitude is allowed to grow with the time window. -/
def WindowClustering (C : ℤ → ℝ → ℂ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ A ξ : ℝ, ExponentialClusteringOn C T A ξ

lemma ExponentialClustering.to_on
    {C : ℤ → ℝ → ℂ} {A ξ T : ℝ}
    (h : ExponentialClustering C A ξ) : ExponentialClusteringOn C T A ξ := by
  rcases h with ⟨hA, hξ, hbound⟩
  refine ⟨hA, hξ, ?_⟩
  intro x t _
  exact hbound x t

lemma ExponentialClusteringOn.summable_moment
    {C : ℤ → ℝ → ℂ} {A ξ T : ℝ}
    (h : ExponentialClusteringOn C T A ξ) {t : ℝ} (ht : |t| ≤ T) :
    Summable (fun x : ℤ => (x : ℝ) ^ 2 * (C x t - C x 0).re) := by
  rcases h with ⟨hA, hξ, hbound⟩
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · have hmajor : Summable (fun n : ℕ => A * ((n : ℝ) ^ 2 * Real.exp (-ξ * (n : ℝ)))) := by
      simpa [mul_assoc] using
        (Real.summable_pow_mul_exp_neg_nat_mul 2 hξ).mul_left A
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hmajor
    intro n
    have hpoly : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hdiff := Complex.abs_re_le_norm (C (n : ℤ) t - C (n : ℤ) 0)
    have hcl := hbound (n : ℤ) t ht
    calc
      ‖((n : ℤ) : ℝ) ^ 2 * (C (n : ℤ) t - C (n : ℤ) 0).re‖ =
          (n : ℝ) ^ 2 * |(C (n : ℤ) t - C (n : ℤ) 0).re| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg]
        · simp
        · positivity
      _ ≤ (n : ℝ) ^ 2 * ‖C (n : ℤ) t - C (n : ℤ) 0‖ :=
        mul_le_mul_of_nonneg_left hdiff hpoly
      _ ≤ (n : ℝ) ^ 2 * (A * Real.exp (-ξ * |((n : ℤ) : ℝ)|)) :=
        mul_le_mul_of_nonneg_left hcl hpoly
      _ = A * ((n : ℝ) ^ 2 * Real.exp (-ξ * (n : ℝ))) := by
        simp [abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)]
        ring

  · have hmajor : Summable (fun n : ℕ => A * ((n : ℝ) ^ 2 * Real.exp (-ξ * (n : ℝ)))) := by
      simpa [mul_assoc] using
        (Real.summable_pow_mul_exp_neg_nat_mul 2 hξ).mul_left A
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_ hmajor
    intro n
    have hpoly : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
    have hdiff := Complex.abs_re_le_norm (C (-(n : ℤ)) t - C (-(n : ℤ)) 0)
    have hcl := hbound (-(n : ℤ)) t ht
    calc
      ‖((↑(-(n : ℤ)) : ℝ) ^ 2) *
          (C (-(n : ℤ)) t - C (-(n : ℤ)) 0).re‖ =
          (n : ℝ) ^ 2 * |(C (-(n : ℤ)) t - C (-(n : ℤ)) 0).re| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg]
        · simp
        · positivity
      _ ≤ (n : ℝ) ^ 2 * ‖C (-(n : ℤ)) t - C (-(n : ℤ)) 0‖ :=
        mul_le_mul_of_nonneg_left hdiff hpoly
      _ ≤ (n : ℝ) ^ 2 * (A * Real.exp (-ξ * |((↑(-(n : ℤ)) : ℝ))|)) := by
        have hcl' := mul_le_mul_of_nonneg_left hcl hpoly
        simpa [Int.cast_neg] using hcl'
      _ = A * ((n : ℝ) ^ 2 * Real.exp (-ξ * (n : ℝ))) := by
        simp [Int.cast_neg, abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)]
        ring

lemma WindowClustering.summable_moment {C : ℤ → ℝ → ℂ}
    (h : WindowClustering C) (t : ℝ) :
    Summable (fun x : ℤ => (x : ℝ) ^ 2 * (C x t - C x 0).re) := by
  obtain ⟨_, _, hc⟩ := h |t| (abs_nonneg _)
  exact hc.summable_moment le_rfl

lemma ExponentialClustering.windows {C : ℤ → ℝ → ℂ} {A ξ : ℝ}
    (h : ExponentialClustering C A ξ) : WindowClustering C :=
  fun _ _ => ⟨A, ξ, h.to_on⟩

lemma ExponentialClustering.summable_moment {C : ℤ → ℝ → ℂ} {A ξ : ℝ}
    (h : ExponentialClustering C A ξ) (t : ℝ) :
    Summable (fun x : ℤ => (x : ℝ) ^ 2 * (C x t - C x 0).re) :=
  h.windows.summable_moment t

/-! The summability furnished by exponential clustering lets us define the
diffusion profile itself from the second-moment `tsum`.  The value at time
zero is normalized separately, so that the defining identity remains valid
there as well. -/

noncomputable def diffusionOfCorrelation
    (C : ℤ → ℝ → ℂ) : ℝ → ℝ :=
  fun t => if t = 0 then 0 else
    (1 / t) * ∑' x : ℤ, (x : ℝ) ^ 2 * (C x t - C x 0).re

lemma diffusionOfCorrelation_zero (C : ℤ → ℝ → ℂ) :
    diffusionOfCorrelation C 0 = 0 := by
  simp [diffusionOfCorrelation]

lemma WindowClustering.hasSum_diffusionOfCorrelation
    {C : ℤ → ℝ → ℂ} (h : WindowClustering C) (t : ℝ) :
    HasSum (fun x : ℤ => (x : ℝ) ^ 2 * (C x t - C x 0).re)
      (tD (diffusionOfCorrelation C) t) := by
  have hs : Summable (fun x : ℤ => (x : ℝ) ^ 2 * (C x t - C x 0).re) :=
    h.summable_moment t
  by_cases ht : t = 0
  · subst t
    simp [diffusionOfCorrelation, tD]
  · have hsum := hs.hasSum
    have htarget : tD (diffusionOfCorrelation C) t =
        ∑' x : ℤ, (x : ℝ) ^ 2 * (C x t - C x 0).re := by
      simp [diffusionOfCorrelation, tD, ht]
    simpa [htarget] using hsum

lemma ExponentialClustering.hasSum_diffusionOfCorrelation
    {C : ℤ → ℝ → ℂ} {A ξ : ℝ}
    (h : ExponentialClustering C A ξ) (t : ℝ) :
    HasSum (fun x : ℤ => (x : ℝ) ^ 2 * (C x t - C x 0).re)
      (tD (diffusionOfCorrelation C) t) :=
  h.windows.hasSum_diffusionOfCorrelation t

/-- Pointwise Cauchy convergence of the finite-box local correlations. -/
structure FiniteCorrelationCauchy
    (q : Channel) (β U μ h : ℝ) : Prop where
  cauchy : ∀ x t, CauchySeq (fun n : ℕ => localCorr q β U μ h x t n)

lemma LocalCorrelationLimit.toFiniteCorrelationCauchy
    {q : Channel} {β U μ h : ℝ} {C : ℤ → ℝ → ℂ}
    (input : LocalCorrelationLimit q β U μ h C) :
    FiniteCorrelationCauchy q β U μ h :=
  ⟨fun x t => (input.tendsto x t).cauchySeq⟩

/-- Gibbs boundary comparison for local two-point functions. The two
clearances of length N pay for the time truncation and the thermal boundary
error, respectively. The extra site accommodates the last right bond. -/
structure BoundaryDecayInput
    (q : Channel) (β U μ h : ℝ) where
  B : ℝ → ℝ
  ρ : ℝ
  B_nonneg : ∀ T, 0 ≤ T → 0 ≤ B T
  ρ_nonneg : 0 ≤ ρ
  ρ_lt_one : ρ < 1
  bound : ∀ (x : ℤ) (t T : ℝ) (N n m : ℕ), |t| ≤ T →
    x.natAbs + 2*N + 1 ≤ min n m →
    dist (localCorr q β U μ h x t n) (localCorr q β U μ h x t m) ≤ B T * ρ ^ N

lemma BoundaryDecayInput.toFiniteCorrelationCauchy
    {q : Channel} {β U μ h : ℝ}
    (input : BoundaryDecayInput q β U μ h) :
    FiniteCorrelationCauchy q β U μ h := by
  refine ⟨fun x t => ?_⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one input.ρ_nonneg
    input.ρ_lt_one).const_mul (input.B |t|)
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨x.natAbs+2*N+1, fun m hm n hn =>
    (input.bound x t |t| N m n le_rfl (le_min hm hn)).trans_lt hN⟩

/-- A finite-volume bound that is uniform on every fixed space-time window. -/
structure FiniteVolumeLocalBound
    (q : Channel) (β U μ h : ℝ) where
  bound : ℕ → ℕ → ℝ
  nonneg : ∀ (R T : ℕ), 0 ≤ bound R T
  bound_corr : ∀ (R T : ℕ) (x : ℤ) (t : ℝ) n,
    x.natAbs ≤ R → |t| ≤ (T : ℝ) →
      ‖localCorr q β U μ h x t n‖ ≤ bound R T

/-- The corresponding local boundedness property of an infinite profile. -/
def LocallyBounded
    (C : ℤ → ℝ → ℂ) (M : ℕ → ℕ → ℝ) : Prop :=
  ∀ (R T : ℕ) (x : ℤ) (t : ℝ),
    x.natAbs ≤ R → |t| ≤ (T : ℝ) → ‖C x t‖ ≤ M R T

/-- A fixed time window with constants uniform over all volumes. -/
structure FiniteVolumeClustering
    (q : Channel) (β U μ h T A ξ : ℝ) : Prop where
  positive : 0 < A ∧ 0 < ξ
  bound : ∀ x t, |t| ≤ T → ∀ n,
    ‖localCorr q β U μ h x t n - localCorr q β U μ h x 0 n‖ ≤
      A * Real.exp (-ξ * |(x : ℝ)|)

/-- Exponential clustering on all bounded time windows. -/
def FiniteWindowClustering (q : Channel) (β U μ h : ℝ) : Prop :=
  ∀ T : ℝ, 0 ≤ T → ∃ A ξ : ℝ, FiniteVolumeClustering q β U μ h T A ξ

/-- The limit selected by a complete-space Cauchy construction. -/
noncomputable def finiteCorrelationLimit
    {q : Channel} {β U μ h : ℝ}
    (_input : FiniteCorrelationCauchy q β U μ h) : ℤ → ℝ → ℂ :=
  fun x t => limUnder atTop (fun n : ℕ => localCorr q β U μ h x t n)

lemma finiteCorrelationLimit_is_limit
    {q : Channel} {β U μ h : ℝ}
    (input : FiniteCorrelationCauchy q β U μ h) :
    LocalCorrelationLimit q β U μ h (finiteCorrelationLimit input) := by
  refine ⟨?_⟩
  intro x t
  exact (input.cauchy x t).tendsto_limUnder

noncomputable def BoundaryDecayInput.limit
    {q : Channel} {β U μ h : ℝ}
    (input : BoundaryDecayInput q β U μ h) : ℤ → ℝ → ℂ :=
  finiteCorrelationLimit input.toFiniteCorrelationCauchy

lemma BoundaryDecayInput.local_limit
    {q : Channel} {β U μ h : ℝ}
    (input : BoundaryDecayInput q β U μ h) :
    LocalCorrelationLimit q β U μ h input.limit := by
  exact finiteCorrelationLimit_is_limit input.toFiniteCorrelationCauchy

lemma BoundaryDecayInput.limit_unique
    {q : Channel} {β U μ h : ℝ}
    (input input' : BoundaryDecayInput q β U μ h) :
    input.limit = input'.limit := by
  apply LocalCorrelationLimit.unique input.local_limit input'.local_limit

/-! Any finite-volume observable which agrees eventually with the local Gibbs
correlator has the same thermodynamic limit.  This is a small cylinder/state
interface: the finite observable may be represented in another way, while
the agreement field records the consistency on every fixed local window. -/

structure LocalObservableApproximation
    (q : Channel) (β U μ h : ℝ)
    (O : ℤ → ℝ → ℕ → ℂ) : Prop where
  eventually_eq : ∀ x t,
    O x t =ᶠ[atTop] localCorr q β U μ h x t

lemma LocalObservableApproximation.tendsto_boundary_limit
    {q : Channel} {β U μ h : ℝ}
    {O : ℤ → ℝ → ℕ → ℂ}
    (input : LocalObservableApproximation q β U μ h O)
    (boundary : BoundaryDecayInput q β U μ h) :
    ∀ x t, Tendsto (O x t) atTop (𝓝 (boundary.limit x t)) := by
  intro x t
  exact (Filter.tendsto_congr' (input.eventually_eq x t)).mpr
    (boundary.local_limit.tendsto x t)

lemma LocalObservableApproximation.limit_unique
    {q : Channel} {β U μ h : ℝ}
    {O : ℤ → ℝ → ℕ → ℂ}
    (input : LocalObservableApproximation q β U μ h O)
    (boundary boundary' : BoundaryDecayInput q β U μ h) :
    boundary.limit = boundary'.limit := by
  funext x t
  exact tendsto_nhds_unique
    (input.tendsto_boundary_limit boundary x t)
    (input.tendsto_boundary_limit boundary' x t)

lemma finiteCorrelationLimit_locally_bounded
    {q : Channel} {β U μ h : ℝ}
    (input : FiniteCorrelationCauchy q β U μ h)
    (bound : FiniteVolumeLocalBound q β U μ h) :
    LocallyBounded (finiteCorrelationLimit input) bound.bound := by
  intro R T x t hx ht
  have hlim : Tendsto
      (fun n : ℕ => ‖localCorr q β U μ h x t n‖)
      atTop (𝓝 ‖finiteCorrelationLimit input x t‖) :=
    ((finiteCorrelationLimit_is_limit input).tendsto x t).norm
  exact le_of_tendsto hlim
    (Eventually.of_forall (fun n => bound.bound_corr R T x t n hx ht))

lemma BoundaryDecayInput.locally_bounded_limit
    {q : Channel} {β U μ h : ℝ}
    (input : BoundaryDecayInput q β U μ h)
    (bound : FiniteVolumeLocalBound q β U μ h) :
    LocallyBounded input.limit bound.bound := by
  exact finiteCorrelationLimit_locally_bounded
    input.toFiniteCorrelationCauchy bound

lemma finiteCorrelationLimit_toFiniteCorrelationCauchy_eq
    {q : Channel} {β U μ h : ℝ} {C : ℤ → ℝ → ℂ}
    (input : LocalCorrelationLimit q β U μ h C) :
    finiteCorrelationLimit input.toFiniteCorrelationCauchy = C := by
  funext x t
  exact tendsto_nhds_unique
    ((input.toFiniteCorrelationCauchy.cauchy x t).tendsto_limUnder)
    (input.tendsto x t)

lemma finiteCorrelationLimit_is_exponentially_clustering
    {q : Channel} {β U μ h A ξ : ℝ}
    (input : FiniteCorrelationCauchy q β U μ h)
    {T : ℝ} (hcl : FiniteVolumeClustering q β U μ h T A ξ) :
    ExponentialClusteringOn (finiteCorrelationLimit input) T A ξ := by
  refine ⟨hcl.positive.1, hcl.positive.2, ?_⟩
  intro x t ht'
  have hlim : Tendsto
      (fun n : ℕ => ‖localCorr q β U μ h x t n - localCorr q β U μ h x 0 n‖)
      atTop (𝓝 ‖finiteCorrelationLimit input x t - finiteCorrelationLimit input x 0‖) := by
    have ht := (finiteCorrelationLimit_is_limit input).tendsto x t
    have h0 := (finiteCorrelationLimit_is_limit input).tendsto x 0
    have hsub := ht.sub h0
    exact hsub.norm
  exact le_of_tendsto hlim (Eventually.of_forall (hcl.bound x t ht'))

lemma FiniteWindowClustering.limit
    {q : Channel} {β U μ h : ℝ}
    (hc : FiniteWindowClustering q β U μ h)
    (input : FiniteCorrelationCauchy q β U μ h) :
    WindowClustering (finiteCorrelationLimit input) := by
  intro T hT
  obtain ⟨A, ξ, h⟩ := hc T hT
  exact ⟨A, ξ, finiteCorrelationLimit_is_exponentially_clustering input h⟩

/-- Inputs for an infinite thermal profile.  The moment sum is explicit so no
unproved summability claim is hidden in the interface. -/
structure InfiniteThermalInputs
    (q : Channel) (β U μ h : ℝ) (D : ℝ → ℝ) where
  C : ℤ → ℝ → ℂ
  local_limit : LocalCorrelationLimit q β U μ h C
  clustering : WindowClustering C
  moment_sum : ∀ t, HasSum
    (fun x : ℤ => (x : ℝ) ^ 2 * (C x t - C x 0).re) (tD D t)

/-- An infinite thermal input directly supplies the `HasProfile` specification. -/
lemma hasProfile_of_infiniteThermalInputs
    {q : Channel} {β U μ h : ℝ} {D : ℝ → ℝ}
    (input : InfiniteThermalInputs q β U μ h D) (hD : D 0 = 0) :
    HasProfile q β U μ h D := by
  refine ⟨hD, input.C, input.local_limit.tendsto, input.moment_sum⟩

/-- A bundled form where the value at time zero is part of the input. -/
structure InfiniteThermalProfile
    (q : Channel) (β U μ h : ℝ) (D : ℝ → ℝ) where
  zero : D 0 = 0
  input : InfiniteThermalInputs q β U μ h D

lemma InfiniteThermalProfile.hasProfile
    {q : Channel} {β U μ h : ℝ} {D : ℝ → ℝ}
    (input : InfiniteThermalProfile q β U μ h D) :
    HasProfile q β U μ h D :=
  hasProfile_of_infiniteThermalInputs input.input input.zero

/-- Finite-volume input data whose Cauchy limit has clustering and a convergent
second moment.  The limit function is generated from the finite correlations,
so it need not be supplied as a separate field. -/
structure FiniteThermalInputs
    (q : Channel) (β U μ h : ℝ) (D : ℝ → ℝ) where
  correlations : FiniteCorrelationCauchy q β U μ h
  zero : D 0 = 0
  finite_clustering : FiniteWindowClustering q β U μ h
  moment_sum : ∀ t, HasSum
    (fun x : ℤ => (x : ℝ) ^ 2 *
      (finiteCorrelationLimit correlations x t -
        finiteCorrelationLimit correlations x 0).re) (tD D t)

/-! A finite-volume Cauchy field has a canonical diffusion function obtained
by applying `diffusionOfCorrelation` to its thermodynamic-limit profile. -/

noncomputable def diffusionOfFiniteCorrelation
    {q : Channel} {β U μ h : ℝ}
    (input : FiniteCorrelationCauchy q β U μ h) : ℝ → ℝ :=
  diffusionOfCorrelation (finiteCorrelationLimit input)

/-- A convenience constructor from an explicit boundary-decoupling estimate.
The only remaining fields are the finite-volume clustering estimate, the
zero-time normalization, and the second-moment summability statement. -/
theorem FiniteThermalInputs.of_boundary_decay
    {q : Channel} {β U μ h : ℝ} {D : ℝ → ℝ}
    (boundary : BoundaryDecayInput q β U μ h)
    (zero : D 0 = 0)
    (finite_clustering : FiniteWindowClustering q β U μ h)
    (moment_sum : ∀ t, HasSum
      (fun x : ℤ => (x : ℝ) ^ 2 *
        (finiteCorrelationLimit (boundary.toFiniteCorrelationCauchy) x t -
          finiteCorrelationLimit (boundary.toFiniteCorrelationCauchy) x 0).re) (tD D t)) :
    FiniteThermalInputs q β U μ h D :=
  { correlations := boundary.toFiniteCorrelationCauchy
    zero := zero
    finite_clustering := finite_clustering
    moment_sum := moment_sum }

/-- Boundary decay and finite-volume clustering determine a complete
`FiniteThermalInputs` package when the diffusion function is chosen from the
limiting second-moment `tsum`. -/
theorem FiniteThermalInputs.of_boundary_decay_auto
    {q : Channel} {β U μ h : ℝ}
    (boundary : BoundaryDecayInput q β U μ h)
    (finite_clustering : FiniteWindowClustering q β U μ h) :
    FiniteThermalInputs q β U μ h
      (diffusionOfFiniteCorrelation boundary.toFiniteCorrelationCauchy) := by
  have hlimcl := finite_clustering.limit boundary.toFiniteCorrelationCauchy
  refine
    { correlations := boundary.toFiniteCorrelationCauchy
      zero := diffusionOfCorrelation_zero _
      finite_clustering := finite_clustering
      moment_sum := ?_ }
  intro t
  exact hlimcl.hasSum_diffusionOfCorrelation t

lemma FiniteThermalInputs.exponential_clustering
    {q : Channel} {β U μ h : ℝ} {D : ℝ → ℝ}
    (input : FiniteThermalInputs q β U μ h D) :
    WindowClustering (finiteCorrelationLimit input.correlations) :=
  input.finite_clustering.limit input.correlations

/-- Finite-volume Cauchy data produce the infinite thermal profile. -/
noncomputable def FiniteThermalInputs.toInfiniteThermalProfile
    {q : Channel} {β U μ h : ℝ} {D : ℝ → ℝ}
    (input : FiniteThermalInputs q β U μ h D) :
    InfiniteThermalProfile q β U μ h D where
  zero := input.zero
  input :=
    { C := finiteCorrelationLimit input.correlations
      local_limit := finiteCorrelationLimit_is_limit input.correlations
      clustering := input.exponential_clustering
      moment_sum := input.moment_sum }

/-- A finite Cauchy input directly supplies the `HasProfile` specification once
its zero-time normalization, clustering, and moment sum are provided. -/
lemma hasProfile_of_finiteThermalInputs
    {q : Channel} {β U μ h : ℝ} {D : ℝ → ℝ}
    (input : FiniteThermalInputs q β U μ h D) :
    HasProfile q β U μ h D := by
  exact input.toInfiniteThermalProfile.hasProfile

/-- The same automatic construction directly yields the profile predicate. -/
theorem hasProfile_of_boundary_decay_auto
    {q : Channel} {β U μ h : ℝ}
    (boundary : BoundaryDecayInput q β U μ h)
    (finite_clustering : FiniteWindowClustering q β U μ h) :
    HasProfile q β U μ h
      (diffusionOfFiniteCorrelation boundary.toFiniteCorrelationCauchy) := by
  exact hasProfile_of_finiteThermalInputs
    (FiniteThermalInputs.of_boundary_decay_auto boundary finite_clustering)

/-- Boundary decay, finite-volume clustering, and the limiting second-moment
sum are sufficient to build the full `HasProfile` witness directly. -/
theorem hasProfile_of_boundary_decay
    {q : Channel} {β U μ h : ℝ} {D : ℝ → ℝ}
    (boundary : BoundaryDecayInput q β U μ h)
    (zero : D 0 = 0)
    (finite_clustering : FiniteWindowClustering q β U μ h)
    (moment_sum : ∀ t, HasSum
      (fun x : ℤ => (x : ℝ) ^ 2 *
        (finiteCorrelationLimit (boundary.toFiniteCorrelationCauchy) x t -
          finiteCorrelationLimit (boundary.toFiniteCorrelationCauchy) x 0).re) (tD D t)) :
    HasProfile q β U μ h D := by
  exact hasProfile_of_finiteThermalInputs
    (FiniteThermalInputs.of_boundary_decay boundary zero finite_clustering moment_sum)

end Hubbard
