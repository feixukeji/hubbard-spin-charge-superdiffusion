module

public import Hubbard.RingTestPower

/-!
# Dyadic scale count and ring length for the all-time lower bound

For every fixed first index j₀ we choose k by rounding down a small
multiple of log log log T. The last dyadic radius to the fourth power
is at most log log T. The moment cost is then smaller than T^δ for
every positive δ, uniformly over the admissible polynomial degrees.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingTest
open RingWindow Thermal

open Real

def scaleCount (T : ℝ) := ⌊log (log (log T)) / (8 * log 2)⌋₊

def maxRadius (j k : ℕ) : ℝ := 2^(j+k)

def momentCost (C : ℝ) (d : ℕ) : ℝ := exp (C * ((d:ℝ)+1)^C)

def halfLength (T : ℝ) := ⌈speed * (1+T) / 2⌉₊

def lengthFactor : ℝ := 2*speed + 2

theorem lengthFactor_pos : 0 < lengthFactor := by
  unfold lengthFactor
  linarith [one_le_speed]

theorem length_bounds {T : ℝ} (ht : 1 ≤ T) :
    speed * (1+T) ≤ ((2*halfLength T:ℕ):ℝ) ∧
    ((2*halfLength T:ℕ):ℝ) ≤ lengthFactor * T := by
  have hs : 0 < speed := by linarith [one_le_speed]
  unfold halfLength lengthFactor
  push_cast
  constructor
  · linarith [Nat.le_ceil (speed * (1+T) / 2)]
  · linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ speed * (1+T) / 2),
      mul_le_mul_of_nonneg_left ht hs.le]

theorem scaleCount_bounds (j : ℕ) :
    ∀ᶠ T : ℝ in atTop, (1:ℝ) ≤ scaleCount T ∧
      log (log (log T)) / (16 * log 2) ≤ scaleCount T ∧
      maxRadius j (scaleCount T) ^ 2 ≤ √(log (log T)) := by
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hl := tendsto_log_atTop.comp tendsto_log_atTop
  have hk := (tendsto_log_atTop.comp hl).atTop_div_const
    (show 0 < 8 * log 2 by positivity)
  filter_upwards [hl.eventually_gt_atTop 0,hk.eventually_ge_atTop ((j:ℝ)+2)] with T ht hx
  change 0 < log (log T) at ht
  change (j:ℝ)+2 ≤ log (log (log T)) / (8 * log 2) at hx
  unfold scaleCount
  have h₀ := Nat.lt_floor_add_one (log (log (log T)) / (8 * log 2))
  have h₁ := Nat.floor_le (le_trans (by positivity) hx)
  refine ⟨by linarith [Nat.cast_nonneg (α := ℝ) j],?_,?_⟩
  · rw [show log (log (log T)) / (16 * log 2) =
        log (log (log T)) / (8 * log 2) / 2 by ring]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · apply Real.le_sqrt_of_sq_le
    unfold maxRadius
    rw [← Real.log_le_log_iff (by positivity) ht,log_pow,log_pow,log_pow]
    push_cast
    linarith [(le_div_iff₀ (by positivity : 0 < 8 * log 2)).mp hx,
      (le_div_iff₀ (by positivity : 0 < 8 * log 2)).mp h₁,h₂]

variable {C δ γ : ℝ}

/-- Subpower growth of the explicit moment cost, before choosing the saving. -/
theorem momentCost_bound (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ d : ℕ, (d:ℝ) ≤ exp (C * √(log (log T))) →
      momentCost C d ≤ T^δ := by
  have hl := tendsto_log_atTop.comp tendsto_log_atTop
  have hr := tendsto_sqrt_atTop.comp hl
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0, hl.eventually_ge_atTop 0,
      hr.eventually_ge_atTop (C^2 + 1),
      hr.eventually_ge_atTop (log C + C * log 2 - log δ),
      eventually_gt_atTop (0:ℝ)] with T ht hv hs hu ht₀
  change 0 ≤ log (log T) at hv
  change C^2 + 1 ≤ √(log (log T)) at hs
  change log C + C * log 2 - log δ ≤ √(log (log T)) at hu
  intro d hd
  have hd' : (d:ℝ)+1 ≤ 2 * exp (C * √(log (log T))) := by
    linarith [Real.one_le_exp_iff.mpr (by positivity : 0 ≤ C * √(log (log T)))]
  rw [momentCost, Real.rpow_def_of_pos ht₀, exp_le_exp]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hd' hC.le) hC.le).trans ?_
  rw [← Real.log_le_log_iff (by positivity) (mul_pos ht hδ),
    log_mul hC.ne' (by positivity),log_rpow (by positivity),
    log_mul (by positivity) (exp_pos _).ne',log_exp,log_mul ht.ne' hδ.ne']
  have h := mul_le_mul_of_nonneg_right hs (sqrt_nonneg (log (log T)))
  rw [← sq,sq_sqrt hv] at h
  linarith

theorem cost_on_scales (j : ℕ) (hC : 0 < C) (hδ : 0 < δ) :
    ∀ᶠ T : ℝ in atTop, ∀ d : ℕ,
      (d:ℝ) ≤ exp (C * maxRadius j (scaleCount T)^2) →
      momentCost C d ≤ T^δ := by
  filter_upwards [scaleCount_bounds j,momentCost_bound hC hδ] with T hs hc
  intro d hd
  exact hc d (hd.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2.2 hC.le)))

end Hubbard.Line.RingTest
