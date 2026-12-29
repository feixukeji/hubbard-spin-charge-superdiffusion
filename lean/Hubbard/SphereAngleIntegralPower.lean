module

public import Hubbard.SphereJacobi
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Endpoint control from angular projection moments

We use the dyadic powers `2^j - 1`. Their zeroth term is one, while
their moment denominators are exactly `2^j`. After weighting by
`2^(3j/4)` the series has a uniformly bounded integral. Almost sure
summability excludes the endpoint and gives an integrable majorant
for the negative power of the gap.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal
namespace Hubbard.Sphere

variable {α : Type*} [MeasurableSpace α]

def ProjectionMoments (μ : Measure α) (t : ℝ) (U : α → ℝ) : Prop :=
  ∀ n : ℕ, |(∫ x, U x ^ n ∂μ) - 1 / ((n:ℝ)+1)| ≤
    8 * Real.exp 1 * Real.exp (-t) / ((n:ℝ)+1)

def TangentMoments (μ : Measure α) (t : ℝ) (U T : α → ℝ) : Prop :=
  ∀ n : ℕ, |∫ x, T x * U x ^ n ∂μ| ≤
    16 * Real.exp 1 * Real.exp (-t) / (((n:ℝ)+1) * ((n:ℝ)+2))

namespace Angle

def weight : ℝ := (2:ℝ) ^ (3/4:ℝ)

theorem weight_ge_one : 1 ≤ weight :=
  Real.one_le_rpow (by norm_num) (by norm_num)

theorem ratio_lt_one : weight / 2 < 1 := by
  rw [div_lt_one (by norm_num : (0:ℝ) < 2)]
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
    (by norm_num : (3/4:ℝ) < 1)).trans_eq (Real.rpow_one _)

def term (j : ℕ) (u : ℝ) := weight ^ j * u ^ (2^j - 1 : ℕ)

theorem term_nonneg (j : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ term j u :=
  mul_nonneg (pow_nonneg (zero_le_one.trans weight_ge_one) _) (pow_nonneg hu _)

@[simp] theorem term_zero (u : ℝ) : term 0 u = 1 := by simp [term]

private theorem scale_exists {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    ∃ j : ℕ, 1 / (1-u) ≤ 4 * (2:ℝ)^j ∧ 1/2 ≤ u^(2^j-1 : ℕ) := by
  have hp := sub_pos.mpr hu'
  by_cases h : 1 ≤ 1 / (2 * (1-u))
  · obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ) < 2)
    refine ⟨j, ?_, ?_⟩
    · rw [div_le_iff₀ hp]
      rw [div_lt_iff₀ (by positivity), pow_succ] at hj'
      linarith
    · have hb := one_add_mul_le_pow (a := u-1) (by linarith) (2^j)
      rw [add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat] at hb
      rw [le_div_iff₀ (by positivity)] at hj
      exact (show (1:ℝ)/2 ≤ u^(2^j : ℕ) by linarith).trans
        (pow_le_pow_of_le_one hu hu'.le (Nat.sub_le _ _))
  · refine ⟨0, ?_, by norm_num⟩
    rw [div_le_iff₀ hp, pow_zero]
    rw [not_le, div_lt_iff₀ (by positivity)] at h
    linarith

theorem gap_le_series {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1)
    (hs : Summable fun j => term j u) :
    (1-u) ^ (-(3/4:ℝ)) ≤ 8 * ∑' j, term j u := by
  obtain ⟨j, hj, huj⟩ := scale_exists hu hu'
  have hp := sub_pos.mpr hu'
  have hw := pow_nonneg (zero_le_one.trans weight_ge_one) j
  have hpow : ((2:ℝ)^j) ^ (3/4:ℝ) = weight ^ j := by
    rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
    rfl
  calc
    _ = (1 / (1-u)) ^ (3/4:ℝ) := by rw [Real.rpow_neg hp.le, one_div, Real.inv_rpow hp.le]
    _ ≤ (4 * (2:ℝ)^j) ^ (3/4:ℝ) := Real.rpow_le_rpow (by positivity) hj (by norm_num)
    _ ≤ 4 * weight ^ j := by
      rw [Real.mul_rpow (by norm_num) (by positivity), hpow]
      exact mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
          (by norm_num : (3/4:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) hw
    _ ≤ 8 * term j u := by
      unfold term
      linarith [mul_le_mul_of_nonneg_left huj hw]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hs.le_tsum j fun i _ => term_nonneg i hu) (by norm_num)

variable {μ : Measure α} [IsProbabilityMeasure μ] {t : ℝ} {U : α → ℝ}

omit [IsProbabilityMeasure μ] in
theorem moment_le (ht : 1 ≤ t) (hm : ProjectionMoments μ t U) (n : ℕ) :
    (∫ x, U x ^ n ∂μ) ≤ 9 / ((n:ℝ)+1) := by
  have h := (abs_le.mp (hm n)).2
  have he : 8 * Real.exp 1 * Real.exp (-t) ≤ 8 := by
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by linarith))
  have h' := h.trans (div_le_div_of_nonneg_right he (by positivity))
  exact (sub_le_iff_le_add.mp h').trans_eq (by rw [← add_div]; norm_num)

theorem integrable_pow (hU : Measurable U) (hu : ∀ᵐ x ∂μ, 0 ≤ U x ∧ U x ≤ 1) (n : ℕ) :
    Integrable (fun x => U x ^ n) μ := by
  refine (integrable_const (1:ℝ)).mono' (hU.pow_const n).aestronglyMeasurable ?_
  filter_upwards [hu] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 _)]
  exact pow_le_one₀ hx.1 hx.2

theorem series_bound (ht : 1 ≤ t) (hU : Measurable U)
    (hu : ∀ᵐ x ∂μ, 0 ≤ U x ∧ U x ≤ 1) (hm : ProjectionMoments μ t U) :
    (∀ᵐ x ∂μ, Summable fun j => term j (U x)) ∧
    Integrable (fun x => ∑' j, term j (U x)) μ ∧
    (∫ x, ∑' j, term j (U x) ∂μ) ≤ 9 * (1 - weight / 2)⁻¹ := by
  let Y := fun j x => term j (U x)
  have hi (j : ℕ) : Integrable (Y j) μ :=
    (integrable_pow hU hu _).const_mul _
  have hnon (j : ℕ) : 0 ≤ᵐ[μ] Y j := hu.mono fun _ h => term_nonneg j h.1
  have hnorm (j : ℕ) : (∫ x, ‖Y j x‖ ∂μ) = ∫ x, Y j x ∂μ := by
    refine integral_congr_ae ((hnon j).mono fun x hx => ?_)
    exact Real.norm_of_nonneg hx
  have hle (j : ℕ) : (∫ x, Y j x ∂μ) ≤ 9 * (weight / 2)^j := by
    have hc : ((↑(2^j-1 : ℕ) : ℝ) + 1) = (2:ℝ)^j := by
      rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^j from one_le_pow₀ (by decide : (1:ℕ) ≤ 2)), Nat.cast_one,
        sub_add_cancel, Nat.cast_pow, Nat.cast_ofNat]
    unfold Y term
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (moment_le ht hm (2^j-1))
      (pow_nonneg (zero_le_one.trans weight_ge_one) j)).trans_eq ?_
    rw [hc, div_pow]
    ring
  have hg := (hasSum_geometric_of_lt_one
    (div_nonneg (zero_le_one.trans weight_ge_one) (by norm_num)) ratio_lt_one).mul_left 9
  have hs : Summable (fun j => ∫ x, ‖Y j x‖ ∂μ) := by
    simp_rw [hnorm]
    exact Summable.of_nonneg_of_le (fun j => integral_nonneg_of_ae (hnon j)) hle hg.summable
  have hsum := hasSum_integral_of_summable_integral_norm hi hs
  have hae : ∀ᵐ x ∂μ, Summable fun j => Y j x := by
    have htop : (∑' j, eLpNorm (Y j) 1 μ) ≠ ∞ := by
      simp_rw [fun j => eLpNorm_one_eq_lintegral_eNorm (hi j).aestronglyMeasurable,
        fun j => (ofReal_integral_norm_eq_lintegral_eNorm (hi j)).symm]
      exact hs.tsum_ofReal_lt_top.ne
    exact (summable_norm_of_tsum_eLpNorm_ne_top le_rfl htop).mono fun _ h => h.of_norm
  refine ⟨hae, ?_, ?_⟩
  · have hl := hsum.summable.le_tsum 0 (fun j _ => integral_nonneg_of_ae (hnon j))
    rw [hsum.tsum_eq] at hl
    have h0 : (∫ x, Y 0 x ∂μ) = 1 := by simp [Y]
    exact Integrable.of_integral_ne_zero (lt_of_lt_of_le (by rw [h0]; norm_num) hl).ne'
  · exact hsum.tsum_eq.symm.trans_le ((hsum.summable.tsum_le_tsum hle hg.summable).trans_eq hg.tsum_eq)

end Angle

def anglePowerCost : ℝ := 8 * (9 * (1 - Angle.weight / 2)⁻¹)

theorem anglePowerCost_pos : 0 < anglePowerCost := by
  have h := sub_pos.mpr Angle.ratio_lt_one
  unfold anglePowerCost
  positivity

variable {μ : Measure α} [IsProbabilityMeasure μ] {t : ℝ} {U : α → ℝ}

theorem angle_power_bound (ht : 1 ≤ t) (hU : Measurable U)
    (hu : ∀ᵐ x ∂μ, 0 ≤ U x ∧ U x ≤ 1) (hm : ProjectionMoments μ t U) :
    (∀ᵐ x ∂μ, U x < 1) ∧
    MemLp (fun x => (1-U x) ^ (-(3/4:ℝ))) 1 μ ∧
    (∫ x, (1-U x) ^ (-(3/4:ℝ)) ∂μ) ≤ anglePowerCost := by
  obtain ⟨hs, hi, he⟩ := Angle.series_bound ht hU hu hm
  have hlt : ∀ᵐ x ∂μ, U x < 1 := by
    filter_upwards [hu, hs] with x hx hxs
    refine lt_of_le_of_ne hx.2 fun h => ?_
    obtain ⟨j, hj⟩ := (hxs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).exists
    have h' : Angle.term j (U x) < 1 := hj
    rw [h, Angle.term, one_pow, mul_one] at h'
    exact h'.not_ge (one_le_pow₀ Angle.weight_ge_one)
  have hb : ∀ᵐ x ∂μ, ‖(1-U x) ^ (-(3/4:ℝ))‖ ≤ 8 * ∑' j, Angle.term j (U x) := by
    filter_upwards [hu, hs, hlt] with x hx hxs hxl
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2) _)]
    exact Angle.gap_le_series hx.1 hxl hxs
  have hpow := (hi.const_mul 8).mono'
    (((measurable_const.sub hU).pow_const (-(3/4:ℝ))).aestronglyMeasurable) hb
  refine ⟨hlt, memLp_one_iff_integrable.mpr hpow, ?_⟩
  refine (integral_mono_ae hpow (hi.const_mul 8)
    (hb.mono fun _ h => (le_abs_self _).trans h)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left he (by norm_num)

end Hubbard.Sphere
