module

public import Hubbard.Spectral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete Fejér approximations to positive correlations

The frequencies are centred before taking the discrete transform. This
keeps the step angle between -π and π without introducing a choice of
representatives modulo a period. The two real Gram forms yield nonnegative
weights. Orthogonality of the grid gives a triangular taper on sampled times.
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Hubbard.Fejer

variable {c : ℝ → ℝ} {N n k : ℕ}

/-- Angle of the centred frequency indexed by `m` on a grid of size `2N`. -/
def angle (N m : ℕ) : ℝ := π * m / N - π

theorem abs_angle_le (hN : 0 < N) {m : ℕ} (hm : m ∈ range (2*N)) :
    |angle N m| ≤ π := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hm' : (m : ℝ) < 2 * N := by exact_mod_cast mem_range.mp hm
  rw [angle, abs_le]
  constructor
  · linarith [show 0 ≤ π * m / (N:ℝ) by positivity]
  · apply sub_le_iff_le_add.mpr
    rw [div_le_iff₀ hN']
    nlinarith [mul_le_mul_of_nonneg_left hm'.le pi_pos.le]

/-- No nonzero alias occurs for a lag strictly between -2N and 2N. -/
theorem sum_cos_angle (hN : 0 < N) (d : ℤ) (hl : -(2 * (N:ℤ)) < d)
    (hr : d < 2 * (N:ℤ)) :
    (∑ m ∈ range (2*N), cos (angle N m * d)) = if d = 0 then 2*(N:ℝ) else 0 := by
  by_cases hd : d = 0
  · subst d
    simp
  rw [ite_eq_right hd]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hm (z : ℤ) : π * d / N ≠ z * (2 * π) := by
    intro he
    have he' : (d : ℝ) = z * (2 * (N:ℝ)) := by
      apply mul_left_cancel₀ pi_ne_zero
      rw [div_eq_iff hN'] at he
      rw [he]
      ring
    have hi : d = z * (2 * (N:ℤ)) := by exact_mod_cast he'
    rcases lt_trichotomy z 0 with h|h|h
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (show z+1 ≤ 0 by omega)
        (show 0 ≤ (N:ℤ) by omega)]
    · simp [h, hd] at hi
    · nlinarith [mul_nonneg (show 0 ≤ z-1 by omega) (show 0 ≤ (N:ℤ) by omega)]
  have he (m : ℕ) : angle N m * d = (π * d / N) * m + (-(d : ℝ) * π) := by
    rw [angle]
    ring
  simp_rw [he]
  rw [Real.sum_cos (2*N) hm]
  have he' : ((2*N : ℕ) : ℝ) * (π * d / N) / 2 = d * π := by
    push_cast
    field_simp
  rw [he', sin_int_mul_pi, zero_mul, zero_div]

/-- Quadratic form of the sampled correlation matrix at angle `θ`. -/
def form (c : ℝ → ℝ) (N n : ℕ) (θ : ℝ) : ℝ :=
  ∑ i ∈ range N, ∑ j ∈ range N,
    c ((i:ℝ)/n - (j:ℝ)/n) * cos (θ * ((i:ℝ) - j))

theorem form_nonneg (h : PositiveCorrelation c) (N n : ℕ) (θ : ℝ) :
    0 ≤ form c N n θ := by
  let s (i : ℕ) : ℝ := (i:ℝ)/n
  let u (i : ℕ) := cos (θ*i)
  let v (i : ℕ) := sin (θ*i)
  have hp := add_nonneg (h.gram_nonneg (range N) u s) (h.gram_nonneg (range N) v s)
  rw [← sum_add_distrib] at hp
  refine hp.trans (le_of_eq ?_)
  unfold form
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sub, cos_sub]
  unfold s u v
  ring

def weight (c : ℝ → ℝ) (N n m : ℕ) : ℝ :=
  (1 / (2 * (N:ℝ) * N)) * form c N n (angle N m)

theorem weight_nonneg (h : PositiveCorrelation c) (N n m : ℕ) : 0 ≤ weight c N n m :=
  mul_nonneg (by positivity) (form_nonneg h ..)

def frequency (N n m : ℕ) : ℝ := angle N m * n

def approx (c : ℝ → ℝ) (N n : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ range (2*N), weight c N n m * cos (frequency N n m * t)

/-- Symmetry of the real correlation absorbs the odd part of the transform. -/
theorem form_mul_cos (h : PositiveCorrelation c) (N n k : ℕ) (θ : ℝ) :
    form c N n θ * cos (θ*k) =
      ∑ i ∈ range N, ∑ j ∈ range N,
        c ((i:ℝ)/n - (j:ℝ)/n) * cos (θ * ((i:ℝ) - j - k)) := by
  let f (i j : ℕ) := c ((i:ℝ)/n - (j:ℝ)/n) * cos (θ * ((i:ℝ) - j))
  let g (i j : ℕ) := c ((i:ℝ)/n - (j:ℝ)/n) * cos (θ * ((i:ℝ) - j - k))
  have he (i j : ℕ) : g i j + g j i = 2 * (f i j * cos (θ*k)) := by
    unfold f g
    rw [← neg_sub ((i:ℝ)/n) ((j:ℝ)/n), h.even,
      show θ * ((j:ℝ) - i - k) = -(θ * ((i:ℝ) - j) + θ*k) by ring, cos_neg,
      show θ * ((i:ℝ) - j - k) = θ * ((i:ℝ) - j) - θ*k by ring, cos_sub, cos_add]
    ring
  have hsum : ∑ i ∈ range N, ∑ j ∈ range N, (g i j + g j i) =
      ∑ i ∈ range N, ∑ j ∈ range N, 2 * (f i j * cos (θ*k)) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at hsum
  rw [sum_comm (f := fun i j => g j i)] at hsum
  change (∑ i ∈ range N, ∑ j ∈ range N, f i j) * cos (θ*k) =
    ∑ i ∈ range N, ∑ j ∈ range N, g i j
  linarith

/-- Orthogonality at each lag of the truncated correlation matrix. -/
theorem sample_sum {i j : ℕ} (hi : i < N) (hj : j < N) (hk : k < N) :
    (∑ m ∈ range (2*N), cos (angle N m * ((i:ℝ) - j - k))) =
      if i = j+k then 2*(N:ℝ) else 0 := by
  have h := sum_cos_angle (show 0 < N by omega) ((i:ℤ) - j - k) (by omega) (by omega)
  simpa only [Int.cast_sub, Int.cast_natCast,
    show (i:ℤ) - j - k = 0 ↔ i = j+k by omega] using h

private theorem diagonal_sum (c : ℝ → ℝ) (n : ℕ) (hk : k < N) :
    (∑ i ∈ range N, ∑ j ∈ range N,
      c ((i:ℝ)/n - (j:ℝ)/n) * (if i = j+k then 2*(N:ℝ) else 0)) =
        ((N:ℝ)-k) * (c ((k:ℝ)/n) * (2*N)) := by
  rw [sum_comm]
  calc
    _ = ∑ j ∈ range N, if j < N-k then c ((k:ℝ)/n) * (2*N) else 0 := by
      refine sum_congr rfl fun j _ => ?_
      simp only [mul_ite, mul_zero, sum_ite_eq', mem_range,
        show j + k < N ↔ j < N-k by omega]
      rw [show ((j + k : ℕ) : ℝ)/n - (j:ℝ)/n = (k:ℝ)/n by push_cast; ring]
    _ = ∑ _j ∈ range (N-k), c ((k:ℝ)/n) * (2*N) := by
      rw [← sum_filter]
      congr 1
      ext j
      rw [mem_filter, mem_range, mem_range]
      omega
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hk.le]

theorem sample_form (h : PositiveCorrelation c) (n : ℕ) (hk : k < N) :
    (∑ m ∈ range (2*N), form c N n (angle N m) * cos (angle N m * k)) =
      ((N:ℝ)-k) * (c ((k:ℝ)/n) * (2*N)) := by
  simp_rw [form_mul_cos h]
  rw [sum_comm, ← diagonal_sum c n hk]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, sample_sum (mem_range.mp hi) (mem_range.mp hj) hk]

/-- Exact triangular interpolation identity on the sampling lattice. -/
theorem approx_sample (h : PositiveCorrelation c) (hn : 0 < n) (hk : k < N) :
    approx c N n ((k:ℝ)/n) = (1 - (k:ℝ)/N) * c ((k:ℝ)/n) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have he (m : ℕ) : frequency N n m * ((k:ℝ)/n) = angle N m * k := by
    rw [frequency]
    field_simp
  simp only [approx, weight, he, mul_assoc (1 / (2 * (N:ℝ) * N))]
  rw [← mul_sum, sample_form h n hk]
  field_simp

theorem approx_zero (c : ℝ → ℝ) (N n : ℕ) :
    approx c N n 0 = ∑ m ∈ range (2*N), weight c N n m := by
  simp [approx]

theorem sum_weight (h : PositiveCorrelation c) (hn : 0 < n) (hN : 0 < N) :
    (∑ m ∈ range (2*N), weight c N n m) = c 0 := by
  simpa only [Nat.cast_zero, zero_div, sub_zero, one_mul, approx_zero] using
    approx_sample h hn hN

theorem approx_neg (c : ℝ → ℝ) (N n : ℕ) (t : ℝ) : approx c N n (-t) = approx c N n t := by
  simp [approx]

end Hubbard.Fejer

