module

public import Hubbard.GevreyGlue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The normalized primitive of the two-sided Gevrey bump
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Gevrey

theorem factorial_split (n i : ℕ) (hi : i ≤ n) :
    (i.factorial : ℝ) * ((n-i).factorial : ℝ) ≤ (n.factorial : ℝ) := by
  norm_cast
  have h := Nat.choose_mul_factorial_mul_factorial hi
  rw [mul_assoc] at h
  exact (Nat.le_mul_of_pos_left _ (Nat.choose_pos hi)).trans_eq h

theorem mul_bound {f g : ℝ → ℝ} {A B R : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 0 ≤ R)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hF : ∀ n x, |iteratedDeriv n f x| ≤ A * R^n * (n.factorial:ℝ)^2)
    (hG : ∀ n x, |iteratedDeriv n g x| ≤ B * R^n * (n.factorial:ℝ)^2)
    (n : ℕ) (x : ℝ) :
    |iteratedDeriv n (f*g) x| ≤ (A*B) * (2*R)^n * (n.factorial:ℝ)^2 := by
  rw [iteratedDeriv_mul (contDiff_infty.mp hf n).contDiffAt (contDiff_infty.mp hg n).contDiffAt]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i:ℝ) * (A * B * R^n * (n.factorial:ℝ)^2) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ (n.choose i : ℝ) by positivity), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine (mul_le_mul (hF i x) (hG (n-i) x) (abs_nonneg _) (by positivity)).trans ?_
      calc
        _ = A * B * (R^i * R^(n-i)) * ((i.factorial:ℝ) * ((n-i).factorial:ℝ))^2 := by ring
        _ ≤ _ := by rw [← pow_add, Nat.add_sub_of_le hi']; gcongr; exact factorial_split n i hi'
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
        Nat.cast_ofNat, mul_pow]
      ring

def bump := expNegInvGlue * (fun x => expNegInvGlue (1-x))

theorem flip_smooth : ContDiff ℝ ∞ (fun x => expNegInvGlue (1-x)) :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  ContDiff.mul expNegInvGlue.contDiff flip_smooth

theorem bump_nonneg (x : ℝ) : 0 ≤ bump x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

theorem bump_le (n : ℕ) (x : ℝ) :
    |iteratedDeriv n bump x| ≤ 16^n * (n.factorial:ℝ)^2 := by
  have h := mul_bound (f := expNegInvGlue) (g := fun y => expNegInvGlue (1-y))
    zero_le_one zero_le_one (show (0:ℝ) ≤ 8 by norm_num) expNegInvGlue.contDiff flip_smooth
    (fun n x => by rw [one_mul]; exact glue_le n x) (fun n x => by
      simp only [iteratedDeriv_comp_const_sub, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
      exact glue_le n _) n x
  simpa only [bump, one_mul, show (2:ℝ)*8 = 16 by norm_num] using h

def area : ℝ := ∫ t in (0:ℝ)..1, bump t

theorem area_pos : 0 < area := by
  refine intervalIntegral.integral_pos zero_lt_one bump_smooth.continuous.continuousOn
    (fun x _ => bump_nonneg x) ⟨1/2, by constructor <;> norm_num, ?_⟩
  exact mul_pos (expNegInvGlue.pos_of_pos (by norm_num))
    (expNegInvGlue.pos_of_pos (by norm_num))

def step (x : ℝ) := (∫ t in (0:ℝ)..x, bump t) / area

theorem step_zero {x : ℝ} (hx : x ≤ 0) : step x = 0 := by
  have h : (∫ t in (0:ℝ)..x, bump t) = ∫ _t in (0:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_ge hx]
    intro t ht
    simp [bump, expNegInvGlue.zero_of_nonpos ht.2]
  simp [step,h]

theorem step_one {x : ℝ} (hx : 1 ≤ x) : step x = 1 := by
  have h : (∫ t in (1:ℝ)..x, bump t) = ∫ _t in (1:ℝ)..x, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hx]
    intro t ht
    simp [bump, expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht.1)]
  rw [step, ← intervalIntegral.integral_add_adjacent_intervals
    (bump_smooth.continuous.intervalIntegrable 0 1)
    (bump_smooth.continuous.intervalIntegrable 1 x), h]
  simp only [intervalIntegral.integral_zero, add_zero]
  exact div_self area_pos.ne'

theorem step_mem (x : ℝ) : step x ∈ Set.Icc (0:ℝ) 1 := by
  rcases le_total x 0 with hx | hx
  · simp [step_zero hx]
  rcases le_total 1 x with hx' | hx'
  · simp [step_one hx']
  refine ⟨div_nonneg (intervalIntegral.integral_nonneg hx fun t _ => bump_nonneg t)
    area_pos.le, (div_le_one area_pos).mpr ?_⟩
  exact intervalIntegral.integral_mono_interval le_rfl hx hx'
    (Filter.Eventually.of_forall bump_nonneg) (bump_smooth.continuous.intervalIntegrable 0 1)

theorem step_hasDerivAt (x : ℝ) : HasDerivAt step (bump x / area) x := by
  have hc := bump_smooth.continuous
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).div_const _

theorem step_deriv : deriv step = fun x => bump x / area :=
  funext fun x => (step_hasDerivAt x).deriv

theorem step_smooth : ContDiff ℝ ∞ step := by
  rw [contDiff_infty_iff_deriv, step_deriv]
  exact ⟨fun x => (step_hasDerivAt x).differentiableAt, bump_smooth.div_const _⟩

theorem step_deriv_le (n : ℕ) (x : ℝ) :
    |iteratedDeriv (n+1) step x| ≤ 16^n * (n.factorial:ℝ)^2 / area := by
  rw [iteratedDeriv_succ', step_deriv, iteratedDeriv_div_const, abs_div, abs_of_pos area_pos]
  exact div_le_div_of_nonneg_right (bump_le n x) area_pos.le

end Hubbard.Gevrey
