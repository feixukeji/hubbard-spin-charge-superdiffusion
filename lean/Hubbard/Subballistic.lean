module

public import Hubbard.CurrentFlow
public import Hubbard.InfiniteThermal
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Conditional Section 5 power estimate

This module isolates the deterministic output of the cubic-primitive iteration.
The local replacement and the correlated-state estimates are explicit fields of
`LocalExpansion` and `CorrelationEstimate`.  No infinite-volume construction is
hidden in a theorem here.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace Hubbard

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [CompleteSpace V] {j : ℝ → V}

/-- The algebraic decomposition produced by one full Section 5 iteration.

`primitive R` is the alternating sum of cubic primitives at scale `R`.  The
field `expansion` records the integrated-current decomposition, while
`primitive_bound` is the norm estimate for the primitive itself.  The defect
estimate is supplied separately by `CorrelationEstimate`, so that the local
replacement and the correlated-state input remain visibly distinct.
-/
structure LocalExpansion (j : ℝ → V) where
  κ : ℝ
  C : ℝ
  evolution : CurrentFlow j
  primitive : ℝ → V
  defect : ℝ → ℝ → V
  κ_pos : 0 < κ
  C_nonneg : 0 ≤ C
  expansion : ∀ {R t : ℝ}, 1 ≤ R → 1 ≤ t →
    integrated j t = evolution.U t (primitive R) - primitive R + defect R t
  primitive_bound : ∀ {R : ℝ}, 1 ≤ R → ‖primitive R‖ ≤ C * R

namespace LocalExpansion

/-- Increase the primitive constant while keeping the same expansion and
defect.  This lets the automatic exponential-to-power bridge choose a
constant large enough for the whole half-line `R ≥ 1`. -/
def with_constant (h : LocalExpansion j) (C' : ℝ) (hC : h.C ≤ C') :
    LocalExpansion j :=
  { κ := h.κ
    C := C'
    evolution := h.evolution
    primitive := h.primitive
    defect := h.defect
    κ_pos := h.κ_pos
    C_nonneg := h.C_nonneg.trans hC
    expansion := h.expansion
    primitive_bound := by
      intro R hR
      exact (h.primitive_bound hR).trans
        (mul_le_mul_of_nonneg_right hC (by linarith)) }

@[simp] lemma with_constant_defect
    (h : LocalExpansion j) (C' : ℝ) (hC : h.C ≤ C') :
    (h.with_constant C' hC).defect = h.defect := rfl

@[simp] lemma with_constant_kappa
    (h : LocalExpansion j) (C' : ℝ) (hC : h.C ≤ C') :
    (h.with_constant C' hC).κ = h.κ := rfl

end LocalExpansion

/-- A correlated-state estimate for the defect in a local expansion.

The estimate is stated directly in the Hilbert norm.  In a concrete Hubbard
construction it is discharged by the clustering/cumulant bounds of Section 5.
-/
structure CorrelationEstimate (defect : ℝ → ℝ → V) (κ C : ℝ) : Prop where
  bound : ∀ {R t : ℝ}, 1 ≤ R → 1 ≤ t →
    ‖defect R t‖ ≤ C * t * R ^ (-κ / 2)

/-- The exponential estimate obtained after applying clustering to the defect.

The field `bound` is the output of the connected-cumulant calculation.  The
power domination field used by `toCorrelationEstimate` is kept explicit.  It
therefore cannot silently turn an unproved thermodynamic clustering argument
into a theorem.
-/
structure DefectExponentialClustering (defect : ℝ → ℝ → V) where
  A : ℝ
  ξ : ℝ
  A_nonneg : 0 ≤ A
  ξ_pos : 0 < ξ
  bound : ∀ {R t : ℝ}, 1 ≤ R → 1 ≤ t →
    ‖defect R t‖ ≤ A * t * Real.exp (-ξ * R)

/-! Exponential tails dominate every fixed inverse power on the half-line
`R ≥ 1`.  This is the analytic bridge used by the automatic Section 5
constructor below. -/

lemma exp_power_domination {A ξ κ : ℝ} (hA : 0 ≤ A) (hξ : 0 < ξ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 1 ≤ R →
      A * Real.exp (-ξ * R) ≤ C * R ^ (-κ / 2) := by
  let p : ℝ := κ / 2
  have hp : 0 < p := by
    dsimp [p]
    positivity
  have hlim : Tendsto (fun R : ℝ => R ^ p * Real.exp (-ξ * R)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p ξ hξ
  have hev : ∀ᶠ R : ℝ in atTop, R ^ p * Real.exp (-ξ * R) ≤ 1 :=
    ((tendsto_order.1 hlim).2 1 zero_lt_one).mono (fun _ h => h.le)
  rcases (eventually_atTop.1 hev) with ⟨M, hM⟩
  let M' : ℝ := max M 1
  have hM1 : 1 ≤ M' := le_max_right _ _
  have hMM : M ≤ M' := le_max_left _ _
  let C : ℝ := A * M' ^ p
  have hpneg : -p = -κ / 2 := by
    dsimp [p]
    ring
  have hMp : 1 ≤ M' ^ p := Real.one_le_rpow hM1 hp.le
  have hM'0 : 0 ≤ M' := zero_le_one.trans hM1
  have hC : 0 ≤ C := mul_nonneg hA (Real.rpow_nonneg hM'0 p)
  refine ⟨C, hC, ?_⟩
  intro R hR
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hRpow : 0 < R ^ p := Real.rpow_pos_of_pos hR0 p
  have hM0 : 0 < M' := lt_of_lt_of_le zero_lt_one hM1
  by_cases hlarge : M' ≤ R
  · have htail : R ^ p * Real.exp (-ξ * R) ≤ 1 := hM R (hMM.trans hlarge)
    have hexp : Real.exp (-ξ * R) ≤ R ^ (-p) := by
      calc
        Real.exp (-ξ * R) ≤ 1 / R ^ p := by
          apply (le_div_iff₀ hRpow).2
          simpa [mul_comm] using htail
        _ = R ^ (-p) := by
          rw [Real.rpow_neg hR0.le, one_div]
    have hAr : A * Real.exp (-ξ * R) ≤ A * R ^ (-p) :=
      mul_le_mul_of_nonneg_left hexp hA
    have hscale : A * R ^ (-p) ≤ C * R ^ (-p) := by
      dsimp [C]
      apply mul_le_mul_of_nonneg_right
      exact (le_mul_of_one_le_right hA hMp)
      exact (Real.rpow_nonneg hR0.le _)
    simpa [hpneg] using hAr.trans hscale
  · have hsmall : R ≤ M' := le_of_not_ge hlarge
    have hpowanti := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (neg_nonpos.mpr hp.le)
    have hpow : M' ^ (-p) ≤ R ^ (-p) := hpowanti hR0 hM0 hsmall
    have hcancel : M' ^ p * M' ^ (-p) = 1 := by
      rw [← Real.rpow_add hM0, add_neg_cancel, Real.rpow_zero]
    have hscale1 : A ≤ C * R ^ (-p) := by
      dsimp [C]
      calc
        A = A * 1 := by ring
        _ = A * (M' ^ p * M' ^ (-p)) := by rw [hcancel]
        _ ≤ A * (M' ^ p * R ^ (-p)) := by
          gcongr
        _ = A * M' ^ p * R ^ (-p) := by ring
    have hneg : -ξ * R ≤ 0 := by nlinarith
    have hexp : Real.exp (-ξ * R) ≤ 1 := Real.exp_le_one_iff.mpr hneg
    have hmul : A * Real.exp (-ξ * R) ≤ A := by
      simpa [mul_comm] using (mul_le_of_le_one_left hA hexp)
    simpa [hpneg] using hmul.trans hscale1

lemma DefectExponentialClustering.toCorrelationEstimate
    {defect : ℝ → ℝ → V} (h : DefectExponentialClustering defect) {κ C : ℝ}
    (domination : ∀ {R : ℝ}, 1 ≤ R →
      h.A * Real.exp (-h.ξ * R) ≤ C * R ^ (-κ / 2)) :
    CorrelationEstimate defect κ C := by
  refine ⟨?_⟩
  intro R t hR ht
  have ht0 : 0 ≤ t := by linarith
  calc
    ‖defect R t‖ ≤ h.A * t * Real.exp (-h.ξ * R) := h.bound hR ht
    _ = t * (h.A * Real.exp (-h.ξ * R)) := by ring
    _ ≤ t * (C * R ^ (-κ / 2)) :=
      mul_le_mul_of_nonneg_left (domination hR) ht0
    _ = C * t * R ^ (-κ / 2) := by ring
/-- A profile-level clustering certificate together with the defect bound needed
for the cubic primitive.  This is the interface between the thermodynamic-limit
clustering input and the Section 5 scale iteration. -/
structure ClusteredDefectInput
    (profile : ℤ → ℝ → ℂ) (defect : ℝ → ℝ → V) where
  A : ℝ
  ξ : ℝ
  profile_clustering : WindowClustering profile
  A_nonneg : 0 ≤ A
  ξ_pos : 0 < ξ
  defect_bound : ∀ {R t : ℝ}, 1 ≤ R → 1 ≤ t →
    ‖defect R t‖ ≤ A * t * Real.exp (-ξ * R)

def ClusteredDefectInput.toDefectExponentialClustering
    {profile : ℤ → ℝ → ℂ} {defect : ℝ → ℝ → V}
    (h : ClusteredDefectInput profile defect) :
    DefectExponentialClustering defect := by
  exact
    { A := h.A
      ξ := h.ξ
      A_nonneg := h.A_nonneg
      ξ_pos := h.ξ_pos
      bound := h.defect_bound }

/-- Finite-volume defect estimates with a common exponential envelope.

`approximant n R t` is the defect at volume `n`, and `limit` is its
pointwise infinite-volume limit.  The uniform envelope is deliberately a
field of this structure, so the passage to the limit below uses no implicit
thermodynamic-state choice. -/
structure FiniteVolumeDefectClustering
    (profile : ℤ → ℝ → ℂ) (limit : ℝ → ℝ → V) where
  A : ℝ
  ξ : ℝ
  profile_clustering : WindowClustering profile
  A_nonneg : 0 ≤ A
  ξ_pos : 0 < ξ
  approximant : ℕ → ℝ → ℝ → V
  approximant_tendsto : ∀ R t,
    Tendsto (fun n : ℕ => approximant n R t) atTop (𝓝 (limit R t))
  bound : ∀ {n : ℕ} {R t : ℝ}, 1 ≤ R → 1 ≤ t →
    ‖approximant n R t‖ ≤ A * t * Real.exp (-ξ * R)

/-- A uniform finite-volume defect envelope survives the infinite-volume
limit and yields the clustered defect input used by Section 5. -/
def FiniteVolumeDefectClustering.toClusteredDefectInput
    {profile : ℤ → ℝ → ℂ} {limit : ℝ → ℝ → V}
    (h : FiniteVolumeDefectClustering profile limit) :
    ClusteredDefectInput profile limit := by
  refine
    { A := h.A
      ξ := h.ξ
      profile_clustering := h.profile_clustering
      A_nonneg := h.A_nonneg
      ξ_pos := h.ξ_pos
      defect_bound := ?_ }
  intro R t hR ht
  have hlim : Tendsto
      (fun n : ℕ => ‖h.approximant n R t‖)
      atTop (𝓝 ‖limit R t‖) :=
    (h.approximant_tendsto R t).norm
  exact le_of_tendsto hlim
    (Eventually.of_forall (fun n => h.bound hR ht))

/-- Combined conditional input for the Section 5 conclusion. -/
structure Section5Input (j : ℝ → V) where
  expansion : LocalExpansion j
  correlation : CorrelationEstimate expansion.defect expansion.κ expansion.C

/-- Build the complete Section 5 input from the local primitive and an
exponential defect estimate.  The final power domination is an explicit
hypothesis, matching the scale-summed clustering estimate in the paper. -/
def Section5Input.of_exponential
    (hexp : LocalExpansion j)
    (cluster : DefectExponentialClustering hexp.defect)
    (domination : ∀ {R : ℝ}, 1 ≤ R →
      cluster.A * Real.exp (-cluster.ξ * R) ≤ hexp.C * R ^ (-hexp.κ / 2)) :
    Section5Input j :=
  { expansion := hexp
    correlation := cluster.toCorrelationEstimate domination }

/-- Build a Section 5 input from exponential clustering alone.  The primitive
constant is enlarged when necessary, which preserves the local expansion and
makes the exponential-to-power domination valid for every `R ≥ 1`. -/
def Section5Input.of_exponential_auto
    (hexp : LocalExpansion j)
    (cluster : DefectExponentialClustering hexp.defect) :
    Section5Input j := by
  let hexists :=
    exp_power_domination (A := cluster.A) (ξ := cluster.ξ) (κ := hexp.κ)
      cluster.A_nonneg cluster.ξ_pos hexp.κ_pos
  let Cexp : ℝ := Classical.choose hexists
  have hspec : 0 ≤ Cexp ∧ ∀ {R : ℝ}, 1 ≤ R →
      cluster.A * Real.exp (-cluster.ξ * R) ≤ Cexp * R ^ (-hexp.κ / 2) := by
    dsimp [Cexp]
    exact Classical.choose_spec hexists
  have hCexp : 0 ≤ Cexp := hspec.1
  have hdom : ∀ {R : ℝ}, 1 ≤ R →
      cluster.A * Real.exp (-cluster.ξ * R) ≤ Cexp * R ^ (-hexp.κ / 2) := hspec.2
  let C' : ℝ := max hexp.C Cexp
  have hC : hexp.C ≤ C' := le_max_left _ _
  have hCexp' : Cexp ≤ C' := le_max_right _ _
  let hexp' : LocalExpansion j := hexp.with_constant C' hC
  have hdom' : ∀ {R : ℝ}, 1 ≤ R →
      cluster.A * Real.exp (-cluster.ξ * R) ≤ C' * R ^ (-hexp.κ / 2) := by
    intro R hR
    exact (hdom hR).trans
      (mul_le_mul_of_nonneg_right hCexp'
        (Real.rpow_nonneg (by linarith) _))
  refine
    { expansion := hexp'
      correlation := ?_ }
  simpa [hexp', LocalExpansion.with_constant] using
    (cluster.toCorrelationEstimate (κ := hexp'.κ) (C := hexp'.C) hdom')

/-- The dynamical defect estimate is supplied separately from clustering
of density correlations on compact time windows. -/
def Section5Input.of_clustered_auto
    {profile : ℤ → ℝ → ℂ}
    (hexp : LocalExpansion j)
    (cluster : ClusteredDefectInput profile hexp.defect) :
    Section5Input j :=
  Section5Input.of_exponential_auto hexp cluster.toDefectExponentialClustering

/-- Variant of `of_exponential` that keeps the limiting profile and its
exponential-clustering statement in the input. -/
def Section5Input.of_clustered
    {profile : ℤ → ℝ → ℂ}
    (hexp : LocalExpansion j)
    (cluster : ClusteredDefectInput profile hexp.defect)
    (domination : ∀ {R : ℝ}, 1 ≤ R →
      cluster.A * Real.exp (-cluster.ξ * R) ≤ hexp.C * R ^ (-hexp.κ / 2)) :
    Section5Input j := by
  refine Section5Input.of_exponential hexp cluster.toDefectExponentialClustering ?_
  intro R hR
  simpa [ClusteredDefectInput.toDefectExponentialClustering] using
    (domination (R := R) hR)
namespace LocalExpansion

/-- The primitive and defect estimates give the integrated-current bound. -/
lemma integrated_bound (h : LocalExpansion j)
    (hc : CorrelationEstimate h.defect h.κ h.C)
    {R t : ℝ} (hR : 1 ≤ R) (ht : 1 ≤ t) :
    ‖integrated j t‖ ≤ 2 * h.C * (R + t * R ^ (-h.κ / 2)) := by
  rw [h.expansion hR ht]
  calc
    ‖h.evolution.U t (h.primitive R) - h.primitive R + h.defect R t‖ ≤
        ‖h.evolution.U t (h.primitive R) - h.primitive R‖ + ‖h.defect R t‖ := norm_add_le _ _
    _ ≤ (‖h.evolution.U t (h.primitive R)‖ + ‖h.primitive R‖) + ‖h.defect R t‖ :=
      add_le_add_left (norm_sub_le _ _) _
    _ = 2 * ‖h.primitive R‖ + ‖h.defect R t‖ := by
      rw [LinearIsometry.norm_map, two_mul]
    _ ≤ 2 * (h.C * R) + (h.C * t * R ^ (-h.κ / 2)) := by
      gcongr
      exact h.primitive_bound hR
      exact hc.bound hR ht
    _ ≤ 2 * h.C * (R + t * R ^ (-h.κ / 2)) := by
      have hrpow : 0 ≤ R ^ (-h.κ / 2) :=
        (Real.rpow_pos_of_pos (lt_of_lt_of_le (by norm_num) hR) _).le
      have ht_nonneg : 0 ≤ t := by linarith
      have hterm : 0 ≤ h.C * t * R ^ (-h.κ / 2) :=
        mul_nonneg (mul_nonneg h.C_nonneg ht_nonneg) hrpow
      nlinarith

end LocalExpansion

namespace Section5Input

/-- The two positive exponents used in the optimized scale choice. -/
def alpha (κ : ℝ) : ℝ := 2 / (2 + κ)
def gamma (κ : ℝ) : ℝ := 2 * κ / (2 + κ)

lemma alpha_pos {κ : ℝ} (hκ : 0 < κ) : 0 < alpha κ := by
  unfold alpha
  positivity

lemma gamma_pos {κ : ℝ} (hκ : 0 < κ) : 0 < gamma κ := by
  unfold gamma
  positivity

lemma alpha_nonneg {κ : ℝ} (hκ : 0 < κ) : 0 ≤ alpha κ := (alpha_pos hκ).le

lemma two_sub_gamma (κ : ℝ) (hκ : 0 < κ) : 2 - gamma κ = 4 / (2 + κ) := by
  unfold gamma
  have hden : 2 + κ ≠ 0 := by linarith
  field_simp [hden]
  ring

lemma two_alpha_eq_two_sub_gamma (κ : ℝ) (hκ : 0 < κ) :
    2 * alpha κ = 2 - gamma κ := by
  unfold alpha gamma
  have hden : 2 + κ ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- Optimising `R + t R^(-κ/2)` at `R = t^(2/(2+κ))`.

This is the elementary real-analysis core of the subballistic estimate.
-/
lemma optimized_scale {κ t : ℝ} (hκ : 0 < κ) (ht : 1 ≤ t) :
    let R := t ^ alpha κ
    R + t * R ^ (-κ / 2) = 2 * t ^ alpha κ := by
  dsimp
  let R : ℝ := t ^ alpha κ
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hR : R = t ^ alpha κ := rfl
  have hscale : t * R ^ (-κ / 2) = t ^ alpha κ := by
    calc
      t * R ^ (-κ / 2) = t * t ^ (alpha κ * (-κ / 2)) := by
        rw [hR, ← Real.rpow_mul ht0.le]
      _ = t ^ (1 : ℝ) * t ^ (alpha κ * (-κ / 2)) := by
        rw [Real.rpow_one]
      _ = t ^ (1 + alpha κ * (-κ / 2)) := by
        rw [← Real.rpow_add ht0]
      _ = t ^ alpha κ := by
        congr 1
        unfold alpha
        have hden : 2 + κ ≠ 0 := by linarith
        field_simp [hden]
        ring
  rw [hscale]
  ring

/-- The conditional Section 5 estimate on the integrated current. -/
theorem integrated_power_bound (h : Section5Input j) :
    ∀ᶠ t : ℝ in atTop,
      ‖integrated j t‖ ≤ 4 * h.expansion.C * t ^ alpha h.expansion.κ := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  let R : ℝ := t ^ alpha h.expansion.κ
  have hκ := h.expansion.κ_pos
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hR1 : 1 ≤ R := by
    dsimp [R]
    exact Real.one_le_rpow ht (alpha_nonneg hκ)
  have hb := h.expansion.integrated_bound h.correlation hR1 ht
  have hopt : R + t * R ^ (-h.expansion.κ / 2) =
      2 * t ^ alpha h.expansion.κ := by
    dsimp [R]
    exact optimized_scale hκ ht
  rw [hopt] at hb
  nlinarith

/-- Pointwise form of the integrated-current estimate on its natural domain
`t ≥ 1`.  This is convenient when the scale iteration needs a concrete time
instead of an eventual filter statement. -/
lemma integrated_power_bound_at (h : Section5Input j)
    {t : ℝ} (ht : 1 ≤ t) :
    ‖integrated j t‖ ≤ 4 * h.expansion.C * t ^ alpha h.expansion.κ := by
  let R : ℝ := t ^ alpha h.expansion.κ
  have hκ := h.expansion.κ_pos
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hR1 : 1 ≤ R := by
    dsimp [R]
    exact Real.one_le_rpow ht (alpha_nonneg hκ)
  have hb := h.expansion.integrated_bound h.correlation hR1 ht
  have hopt : R + t * R ^ (-h.expansion.κ / 2) =
      2 * t ^ alpha h.expansion.κ := by
    dsimp [R]
    exact optimized_scale hκ ht
  rw [hopt] at hb
  nlinarith

/-- Exponential defect clustering and the local expansion together imply the
eventual Section 5 integrated-current power bound. -/
theorem integrated_power_bound_of_exponential
    (hexp : LocalExpansion j)
    (cluster : DefectExponentialClustering hexp.defect) :
    let input := Section5Input.of_exponential_auto hexp cluster
    ∀ᶠ t : ℝ in atTop,
      ‖integrated j t‖ ≤ 4 * input.expansion.C * t ^ alpha input.expansion.κ := by
  dsimp
  exact Section5Input.integrated_power_bound
    (Section5Input.of_exponential_auto hexp cluster)

/-- Profile-level form of the exponential-to-subballistic implication. -/
theorem integrated_power_bound_of_clustered
    {profile : ℤ → ℝ → ℂ}
    (hexp : LocalExpansion j)
    (cluster : ClusteredDefectInput profile hexp.defect) :
    let input := Section5Input.of_clustered_auto hexp cluster
    ∀ᶠ t : ℝ in atTop,
      ‖integrated j t‖ ≤ 4 * input.expansion.C * t ^ alpha input.expansion.κ := by
  dsimp
  exact Section5Input.integrated_power_bound
    (Section5Input.of_clustered_auto hexp cluster)

/-- The Section 5 subballistic power bound for `E(t)=tD(t)`. -/
theorem power_upper (h : Section5Input j) :
    ∀ᶠ t : ℝ in atTop,
      tD (diffusion j) t ≤
        16 * h.expansion.C ^ 2 * t ^ (2 - gamma h.expansion.κ) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), h.integrated_power_bound] with t ht hb
  rw [tD_diffusion]
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hpow : 0 ≤ t ^ alpha h.expansion.κ :=
    (Real.rpow_pos_of_pos ht0 _).le
  have hright : 0 ≤ 4 * h.expansion.C * t ^ alpha h.expansion.κ := by
    exact mul_nonneg (mul_nonneg (by norm_num) h.expansion.C_nonneg) hpow
  have hsquare : ‖integrated j t‖ ^ 2 ≤
      (4 * h.expansion.C * t ^ alpha h.expansion.κ) ^ 2 := by
    nlinarith [norm_nonneg (integrated j t)]
  calc
    ‖integrated j t‖ ^ 2 ≤
        (4 * h.expansion.C * t ^ alpha h.expansion.κ) ^ 2 := hsquare
    _ = 16 * h.expansion.C ^ 2 * t ^ (2 * alpha h.expansion.κ) := by
      have hpow2 : (t ^ alpha h.expansion.κ) ^ 2 =
          t ^ (2 * alpha h.expansion.κ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
        congr 1
        norm_num
        ring
      rw [mul_pow, hpow2]
      ring
    _ = 16 * h.expansion.C ^ 2 * t ^ (2 - gamma h.expansion.κ) := by
      rw [two_alpha_eq_two_sub_gamma _ h.expansion.κ_pos]

/-- Pointwise form of the Section 5 power bound for every `t ≥ 1`. -/
lemma power_upper_at (h : Section5Input j)
    {t : ℝ} (ht : 1 ≤ t) :
    tD (diffusion j) t ≤
      16 * h.expansion.C ^ 2 * t ^ (2 - gamma h.expansion.κ) := by
  rw [tD_diffusion]
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hb := h.integrated_power_bound_at ht
  have hpow : 0 ≤ t ^ alpha h.expansion.κ :=
    (Real.rpow_pos_of_pos ht0 _).le
  have hright : 0 ≤ 4 * h.expansion.C * t ^ alpha h.expansion.κ := by
    exact mul_nonneg (mul_nonneg (by norm_num) h.expansion.C_nonneg) hpow
  have hsquare : ‖integrated j t‖ ^ 2 ≤
      (4 * h.expansion.C * t ^ alpha h.expansion.κ) ^ 2 := by
    nlinarith [norm_nonneg (integrated j t)]
  calc
    ‖integrated j t‖ ^ 2 ≤
        (4 * h.expansion.C * t ^ alpha h.expansion.κ) ^ 2 := hsquare
    _ = 16 * h.expansion.C ^ 2 * t ^ (2 * alpha h.expansion.κ) := by
      have hpow2 : (t ^ alpha h.expansion.κ) ^ 2 =
          t ^ (2 * alpha h.expansion.κ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
        congr 1
        norm_num
        ring
      rw [mul_pow, hpow2]
      ring
    _ = 16 * h.expansion.C ^ 2 * t ^ (2 - gamma h.expansion.κ) := by
      rw [two_alpha_eq_two_sub_gamma _ h.expansion.κ_pos]

/-- Exponential defect clustering and the local expansion together imply the
eventual subballistic bound for `tD(diffusion j)`. -/
theorem power_upper_of_exponential
    (hexp : LocalExpansion j)
    (cluster : DefectExponentialClustering hexp.defect) :
    let input := Section5Input.of_exponential_auto hexp cluster
    ∀ᶠ t : ℝ in atTop,
      tD (diffusion j) t ≤
        16 * input.expansion.C ^ 2 * t ^ (2 - gamma input.expansion.κ) := by
  dsimp
  exact Section5Input.power_upper
    (Section5Input.of_exponential_auto hexp cluster)

/-- Profile-level form of the subballistic conclusion. -/
theorem power_upper_of_clustered
    {profile : ℤ → ℝ → ℂ}
    (hexp : LocalExpansion j)
    (cluster : ClusteredDefectInput profile hexp.defect) :
    let input := Section5Input.of_clustered_auto hexp cluster
    ∀ᶠ t : ℝ in atTop,
      tD (diffusion j) t ≤
        16 * input.expansion.C ^ 2 * t ^ (2 - gamma input.expansion.κ) := by
  dsimp
  exact Section5Input.power_upper
    (Section5Input.of_clustered_auto hexp cluster)

end Section5Input

/-- A numeric certificate for the geometric gain in the Section 5 iteration. -/
structure ScaleIteration where
  mass : ℕ → ℝ
  nonneg : ∀ n, 0 ≤ mass n
  contraction : ∀ n, mass (n + 1) ≤ (1 / 2 : ℝ) * mass n

lemma ScaleIteration.mass_le (h : ScaleIteration) (n : ℕ) :
    h.mass n ≤ (1 / 2 : ℝ) ^ n * h.mass 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        h.mass (n + 1) ≤ (1 / 2 : ℝ) * h.mass n := h.contraction n
        _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * h.mass 0) := by
          gcongr
        _ = (1 / 2 : ℝ) ^ (n + 1) * h.mass 0 := by
          rw [pow_succ]
          ring

end Hubbard
