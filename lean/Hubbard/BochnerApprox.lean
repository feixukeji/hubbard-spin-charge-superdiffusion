module

public import Hubbard.FejerGrid
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise finite cosine approximations on the whole real line

A weighted Cauchy–Schwarz inequality reduces the interpolation error to
the variation over a single sampling step. The centred frequencies ensure
that no frequency advances by more than π during such a step. Continuity
of the given correlation at zero therefore controls every off-grid error.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset Real

namespace Hubbard

namespace Fejer

variable {c : ℝ → ℝ} {N n m : ℕ} {t s : ℝ}

/-- The squared chord length controls the squared difference of real parts. -/
theorem cos_diff_sq_le (x y : ℝ) :
    (cos x - cos y)^2 ≤ 2 * (1 - cos (x-y)) := by
  rw [cos_sub]
  nlinarith [sin_sq_add_cos_sq x, sin_sq_add_cos_sq y, sq_nonneg (sin x - sin y)]

theorem step_cos_le (hN : 0 < N) (hn : 0 < n) (hm : m ∈ range (2*N))
    (ht : |t-s| ≤ 1/(n:ℝ)) :
    (cos (frequency N n m * t) - cos (frequency N n m * s))^2 ≤
      2 * (1 - cos (frequency N n m * (1/(n:ℝ)))) := by
  apply (cos_diff_sq_le _ _).trans
  rw [← mul_sub]
  have ha : |frequency N n m * (1/(n:ℝ))| ≤ π := by
    have he : frequency N n m * (1/(n:ℝ)) = angle N m := by
      rw [frequency]
      field_simp
    rw [he]
    exact abs_angle_le hN hm
  have hb : |frequency N n m * (t-s)| ≤ |frequency N n m * (1/(n:ℝ))| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ))]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have he := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ha hb
  rw [cos_abs, cos_abs] at he
  linarith

theorem variation (h : PositiveCorrelation c) (hN : 0 < N) (hn : 0 < n)
    (ht : |t-s| ≤ 1/(n:ℝ)) :
    (approx c N n t - approx c N n s)^2 ≤
      c 0 * (2 * (c 0 - approx c N n (1/(n:ℝ)))) := by
  rw [← sum_weight h hn hN, approx, approx, approx,
    ← sum_sub_distrib, ← sum_sub_distrib, mul_sum _ _ 2]
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun m _ => weight_nonneg h _ _ m
  · intro m _
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr
      (mul_le_of_le_one_right (weight_nonneg h ..) (cos_le_one _)))
  · intro m hm
    have hl := mul_le_mul_of_nonneg_left (step_cos_le hN hn hm ht)
      (sq_nonneg (weight c N n m))
    rw [← mul_sub, mul_pow]
    exact hl.trans (le_of_eq (by ring))

/-- The box length is quadratic in the inverse time step. -/
def length (n : ℕ) : ℕ := n ^ 2 + 2

theorem length_pos (n : ℕ) : 0 < length n := by unfold length; omega

theorem taper_limit {k : ℕ → ℕ}
    (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t)) :
    Tendsto (fun n => (k n:ℝ)/length n) atTop (𝓝 0) := by
  have hu : Tendsto (fun n => (k n:ℝ)/n * (1/n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hk.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_mul_div_comm, mul_one, ← pow_two]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  simp [length]

theorem grid_limit (h : PositiveCorrelation c) (hc : Continuous c)
    {k : ℕ → ℕ} (hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t)) :
    Tendsto (fun n => approx c (length n) n ((k n:ℝ)/n)) atTop (𝓝 (c t)) := by
  have ht := taper_limit hk
  have hu := (ht.const_sub 1).mul ((hc.tendsto t).comp hk)
  rw [sub_zero, one_mul] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
  have hp : 0 < (length n : ℝ) := by exact_mod_cast length_pos n
  have hlt : k n < length n := by exact_mod_cast (div_lt_one hp).mp hn'
  exact (approx_sample h hn hlt).symm

theorem step_limit (h : PositiveCorrelation c) (hc : Continuous c) :
    Tendsto (fun n => approx c (length n) n (1/(n:ℝ))) atTop (𝓝 (c 0)) := by
  have ht : Tendsto (fun n : ℕ => ((1:ℕ):ℝ)/n) atTop (𝓝 0) := by
    simpa only [Nat.cast_one] using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  simpa only [Nat.cast_one] using grid_limit h hc (k := fun _ => 1) ht

theorem sample_distance (ht : 0 ≤ t) (hn : 0 < n) :
    |t - (⌊t*n⌋₊:ℝ)/n| ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl := Nat.floor_le (mul_nonneg ht hp.le)
  have hr := Nat.lt_floor_add_one (t*n)
  have hs : (⌊t*n⌋₊:ℝ)/n ≤ t := (div_le_iff₀ hp).mpr hl
  rw [abs_of_nonneg (sub_nonneg.mpr hs), sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
  linarith

theorem approx_limit_nonneg (h : PositiveCorrelation c) (hc : Continuous c) (ht : 0 ≤ t) :
    Tendsto (fun n => approx c (length n) n t) atTop (𝓝 (c t)) := by
  let k (n : ℕ) := ⌊t*n⌋₊
  have hk : Tendsto (fun n => (k n:ℝ)/n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop
  let E (n : ℕ) := approx c (length n) n t - approx c (length n) n ((k n:ℝ)/n)
  have hu : Tendsto (fun n => c 0 * (2 * (c 0 - approx c (length n) n (1/(n:ℝ)))))
      atTop (𝓝 0) := by
    simpa only [sub_self, mul_zero] using
      (((step_limit h hc).const_sub (c 0)).const_mul 2).const_mul (c 0)
  have hE : Tendsto (fun n => E n ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun n => sq_nonneg (E n))
      ((eventually_gt_atTop 0).mono fun n hn =>
        variation h (length_pos n) hn (sample_distance ht hn))
  have he : Tendsto E atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    simpa only [Function.comp_def, sqrt_sq_eq_abs, sqrt_zero] using hE.sqrt
  simpa only [E, sub_add_cancel, zero_add] using he.add (grid_limit h hc hk)

theorem approx_limit (h : PositiveCorrelation c) (hc : Continuous c) (t : ℝ) :
    Tendsto (fun n => approx c (length n) n t) atTop (𝓝 (c t)) := by
  rcases le_total 0 t with ht|ht
  · exact approx_limit_nonneg h hc ht
  · simpa only [approx_neg, h.even] using approx_limit_nonneg h hc (neg_nonneg.mpr ht)

end Fejer

/-- A positive continuous real even correlation is a pointwise limit of
nonnegative finite cosine transforms with its exact mass. -/
theorem PositiveCorrelation.finite_approx {c : ℝ → ℝ} (h : PositiveCorrelation c)
    (hc : Continuous c) :
    ∃ (N : ℕ → ℕ) (w ω : ℕ → ℕ → ℝ), (∀ n m, 0 ≤ w n m) ∧
      (∀ n, ∑ m ∈ range (N n), w n m = c 0) ∧
      ∀ t, Tendsto (fun n => ∑ m ∈ range (N n), w n m * cos (ω n m * t)) atTop (𝓝 (c t)) :=
  ⟨fun n => 2 * Fejer.length (n+1), fun n => Fejer.weight c (Fejer.length (n+1)) (n+1),
    fun n => Fejer.frequency (Fejer.length (n+1)) (n+1),
    fun _ _ => Fejer.weight_nonneg h ..,
    fun n => Fejer.sum_weight h (Nat.succ_pos n) (Fejer.length_pos _),
    fun t => (Fejer.approx_limit h hc t).comp (tendsto_add_atTop_nat 1)⟩

end Hubbard
