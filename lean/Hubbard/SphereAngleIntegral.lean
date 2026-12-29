module

public import Hubbard.SphereAngleIntegralLp

/-!
# Angular integrals from Jacobi moment estimates

The logarithmic and geometric series are absolutely integrable on almost
every path. Domination by their integrable absolute sums allows termwise
integration. The errors sum against the same telescoping weights.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Finset
open scoped ENNReal
namespace Hubbard.Sphere

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

namespace Angle

theorem hasSum_weights :
    HasSum (fun n : ℕ => 1 / (((n:ℝ)+1) * ((n:ℝ)+2))) 1 := by
  let b := fun n : ℕ => ((n:ℝ)+1)⁻¹
  have ht : Tendsto b atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have he (n : ℕ) : 1 / (((n:ℝ)+1)*((n:ℝ)+2)) = b n - b (n+1) := by
    unfold b
    rw [Nat.cast_succ, show (n:ℝ)+1+1 = n+2 by ring]
    field_simp
    ring
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity) _).mpr ?_
  simp_rw [he, sum_range_sub']
  simpa [b] using (tendsto_const_nhds (x := b 0)).sub ht

private theorem integral_series {F : ℕ → α → ℝ} {f : α → ℝ}
    (hf : Integrable f μ) (hm : ∀ n, Measurable (F n))
    (hs : ∀ᵐ x ∂μ, HasSum (fun n => F n x) (f x) ∧ HasSum (fun n => ‖F n x‖) ‖f x‖) :
    HasSum (fun n => ∫ x, F n x ∂μ) (∫ x, f x ∂μ) := by
  refine hasSum_integral_of_dominated_convergence (fun n x => ‖F n x‖)
    (fun n => (hm n).aestronglyMeasurable) (fun _ => ae_of_all _ fun _ => le_rfl)
    (hs.mono fun _ h => h.2.summable) ?_ (hs.mono fun _ h => h.1)
  exact hf.norm.congr (hs.mono fun _ h => h.2.tsum_eq.symm)

variable {U T : α → ℝ}

theorem log_series (hU : Measurable U) (hu : ∀ᵐ x ∂μ, 0 ≤ U x ∧ U x < 1)
    (hi : Integrable (fun x => Real.log (1-U x)) μ) :
    HasSum (fun n : ℕ => (∫ x, U x ^ (n+1) ∂μ) / ((n:ℝ)+1))
      (-(∫ x, Real.log (1-U x) ∂μ)) := by
  let F := fun (n : ℕ) (x : α) => U x ^ (n+1) / ((n:ℝ)+1)
  have hs : HasSum (fun n => ∫ x, F n x ∂μ) (∫ x, -Real.log (1-U x) ∂μ) := by
    refine integral_series (F := F) hi.neg (fun n => (hU.pow_const _).div measurable_const) ?_
    filter_upwards [hu] with x hx
    have h := Real.hasSum_pow_div_log_of_abs_lt_one ((abs_of_nonneg hx.1).trans_lt hx.2)
    refine ⟨h, ?_⟩
    have hl := Real.log_nonpos (sub_nonneg.mpr hx.2.le) (sub_le_self 1 hx.1)
    change HasSum (fun n => ‖F n x‖) ‖-Real.log (1-U x)‖
    rw [Real.norm_of_nonneg (neg_nonneg.mpr hl)]
    exact h.congr_fun fun n => Real.norm_of_nonneg
      (div_nonneg (pow_nonneg hx.1 _) (by positivity))
  simpa only [F, integral_div, integral_neg] using hs

theorem ratio_series (hU : Measurable U) (hT : Measurable T)
    (hu : ∀ᵐ x ∂μ, 0 ≤ U x ∧ U x < 1) (hi : Integrable (fun x => T x / (1-U x)) μ) :
    HasSum (fun n : ℕ => ∫ x, T x * U x ^ n ∂μ) (∫ x, T x / (1-U x) ∂μ) := by
  refine integral_series (F := fun (n : ℕ) x => T x * U x ^ n) hi
    (fun _ => hT.mul (hU.pow_const _)) ?_
  filter_upwards [hu] with x hx
  have h := hasSum_geometric_of_lt_one hx.1 hx.2
  constructor
  · rw [div_eq_mul_inv]
    exact h.mul_left (T x)
  · simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hx.1 _),
      abs_of_pos (sub_pos.mpr hx.2)]
    rw [div_eq_mul_inv]
    exact h.mul_left |T x|

end Angle

variable [IsProbabilityMeasure μ] {t : ℝ} {U T : α → ℝ}

/-- The projection moment error retains its original coefficient after integration. -/
theorem angle_log_mean (ht : 1 ≤ t) (hU : Measurable U)
    (hu : ∀ᵐ x ∂μ, 0 ≤ U x ∧ U x ≤ 1) (hm : ProjectionMoments μ t U) :
    |(∫ x, Real.log (1-U x) ∂μ) + 1| ≤ 8 * Real.exp 1 * Real.exp (-t) := by
  have hlt := (angle_power_bound ht hU hu hm).1
  have hi := (angle_log_lp ht hU hu hm).1.integrable (by norm_num)
  have hs := Angle.log_series hU ((hu.mono fun _ h => h.1).and hlt) hi
  have hw := Angle.hasSum_weights
  have h := (hw.sub hs).norm_le_of_bounded (hw.mul_left (8 * Real.exp 1 * Real.exp (-t)))
  rw [sub_neg_eq_add, add_comm, mul_one, Real.norm_eq_abs] at h
  apply h
  intro n
  have hn := hm (n+1)
  rw [Nat.cast_succ, show (n:ℝ)+1+1 = n+2 by ring] at hn
  rw [Real.norm_eq_abs, abs_sub_comm,
    show 1 / (((n:ℝ)+1)*(n+2)) = (1 / ((n:ℝ)+2)) / (n+1) by rw [← div_mul_eq_div_div, mul_comm],
    ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  exact (div_le_div_of_nonneg_right hn (by positivity : 0 ≤ (n:ℝ)+1)).trans_eq
    (by rw [← mul_div_assoc, ← mul_div_assoc, mul_one])

/-- The signed tangent moment bound is summed only after proving integrability. -/
theorem angle_ratio_mean (ht : 1 ≤ t) (hU : Measurable U)
    (hu : ∀ᵐ x ∂μ, 0 ≤ U x ∧ U x ≤ 1) (hm : ProjectionMoments μ t U)
    (hT : Measurable T) (hb : ∀ᵐ x ∂μ, |T x| ≤ 2 * Real.sqrt (1-U x))
    (hq : TangentMoments μ t U T) :
    |∫ x, T x / (1-U x) ∂μ| ≤ 16 * Real.exp 1 * Real.exp (-t) := by
  have hlt := (angle_power_bound ht hU hu hm).1
  have hi := (angle_ratio_lp ht hU hu hm hT hb).1.integrable
    (ENNReal.one_le_ofReal.mpr (by norm_num))
  have hs := Angle.ratio_series hU hT ((hu.mono fun _ h => h.1).and hlt) hi
  have h := hs.norm_le_of_bounded (Angle.hasSum_weights.mul_left (16 * Real.exp 1 * Real.exp (-t)))
  rw [mul_one, Real.norm_eq_abs] at h
  exact h fun n => by rw [Real.norm_eq_abs, ← mul_div_assoc, mul_one]; exact hq n

universe u

/-- One constant for all probability spaces. The projection conclusions precede
the quantifier over the tangent variable. -/
theorem angle_integral_bounds :
    ∃ C > (0:ℝ), ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (t : ℝ), 1 ≤ t → ∀ U : α → ℝ, Measurable U →
      (∀ᵐ x ∂μ, 0 ≤ U x ∧ U x ≤ 1) → ProjectionMoments μ t U →
      (∀ᵐ x ∂μ, U x < 1) ∧
      MemLp (fun x => (1-U x) ^ (-(3/4:ℝ))) 1 μ ∧
      (∫ x, (1-U x) ^ (-(3/4:ℝ)) ∂μ) ≤ C ∧
      MemLp (fun x => Real.log (1-U x)) 8 μ ∧
      lpNorm (fun x => Real.log (1-U x)) 8 μ ≤ C ∧
      |(∫ x, Real.log (1-U x) ∂μ) + 1| ≤ C * Real.exp (-t) ∧
      ∀ T : α → ℝ, Measurable T → (∀ᵐ x ∂μ, |T x| ≤ 2 * Real.sqrt (1-U x)) →
        TangentMoments μ t U T →
        MemLp (fun x => T x / (1-U x)) (ENNReal.ofReal (3/2)) μ ∧
        lpNorm (fun x => T x / (1-U x)) (ENNReal.ofReal (3/2)) μ ≤ C ∧
        |∫ x, T x / (1-U x) ∂μ| ≤ C * Real.exp (-t) := by
  let C := max (max anglePowerCost angleLogCost) (max angleRatioCost (16 * Real.exp 1))
  have hp : anglePowerCost ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hl : angleLogCost ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hr : angleRatioCost ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h16 : 16 * Real.exp 1 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have h8 : 8 * Real.exp 1 ≤ C := by linarith [Real.exp_pos 1]
  refine ⟨C, anglePowerCost_pos.trans_le hp, ?_⟩
  intro α m μ hμ t ht U hU hu hm
  obtain ⟨hlt, hi, he⟩ := angle_power_bound ht hU hu hm
  obtain ⟨hi', he'⟩ := angle_log_lp ht hU hu hm
  refine ⟨hlt, hi, he.trans hp, hi', he'.trans hl,
    (angle_log_mean ht hU hu hm).trans (mul_le_mul_of_nonneg_right h8 (Real.exp_pos _).le), ?_⟩
  intro T hT hb hq
  obtain ⟨hi'', he''⟩ := angle_ratio_lp ht hU hu hm hT hb
  exact ⟨hi'', he''.trans hr, (angle_ratio_mean ht hU hu hm hT hb hq).trans
    (mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le)⟩

end Hubbard.Sphere
