module

public import Hubbard.SphereDyadicEvolution

/-!
# Uniform bounds for the common-noise correction

Only inner products of the correction noise with unit directions are
needed. The projected noise identity bounds them directly, and the same
geometric sums control every choice of the directions.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Sphere.Dyadic
open Finset

private theorem inner_le_two {n m : Direction}
    (hn : inner3 n n ≤ 2) (hm : inner3 m m ≤ 2) : |inner3 n m| ≤ 2 := by
  refine (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp ?_
  rw [sq_abs, sq (2 : ℝ)]
  exact (inner3_cauchy n m).trans (mul_le_mul hn hm (inner3_nonneg m) (by norm_num))

private theorem column_sq {n : Direction} (hn : unit n) (a : Fin 3) :
    inner3 (column n a) (column n a) ≤ 2 := by
  rw [column_inner hn, ite_eq_left rfl]
  nlinarith [sq_nonneg (n a)]

theorem contraction_le {n m : Direction} (hn : unit n) (hm : unit m) :
    |contraction n m| ≤ 6 := by
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_card_nsmul _ _ 2 (fun a _ =>
    inner_le_two (column_sq hn a) (column_sq hm a))).trans ?_
  norm_num

private theorem projected_le {v n m : Direction} (hv : unit v) (hn : unit n) (hm : unit m) :
    |inner3 v (projectedNoise n m)| ≤ 2 := by
  refine inner_le_two (by rw [inner3_self hv]; norm_num) ?_
  rw [projectedNoise_pair hn, inner3_self hm]
  nlinarith [sq_nonneg (inner3 n m)]

theorem pairNoise_le {v n m : Direction} (hv : unit v) (hn : unit n) (hm : unit m)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |inner3 v (pairNoise a b n m)| ≤ (a+b)*2 := by
  rw [pairNoise, inner3_add_right, inner3_smul_right, inner3_smul_right, add_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (projected_le hv hn hm) ha)
    (mul_le_mul_of_nonneg_left (projected_le hv hm hn) hb)

variable {k : ℕ} {n : Fin k → Direction}

private theorem abs_double {F U : Fin k → Fin k → ℝ} (h : ∀ i l, |F i l| ≤ U i l) :
    |∑ i, ∑ l, F i l| ≤ ∑ i, ∑ l, U i l :=
  (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun l _ => h i l))

theorem correction_le (j : ℕ) (hn : ∀ i, unit (n i)) :
    |correction (radius j k) n| ≤ 8 := by
  refine le_trans (abs_double ?_) (weight_sum j k)
  intro i l
  rw [abs_mul, abs_of_nonneg (weight_nonneg ..)]
  exact mul_le_of_le_one_right (weight_nonneg ..) (inner3_bound (hn i) (inner3_self (hn l)).le)

theorem remaining_le (j : ℕ) (hn : ∀ i, unit (n i)) :
    |remaining (radius j k) n| ≤ 24*(k : ℝ) := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (kernel_sum j k)
    (by norm_num : (0 : ℝ) ≤ 6)).trans_eq (by ring))
  simp only [Finset.sum_mul]
  refine abs_double fun i l => ?_
  have h := kernel_nonneg (radius_pos j i).le (radius_pos j l).le
  rw [abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (contraction_le (hn i) (hn l)) h

theorem velocity_le (j : ℕ) (hn : ∀ i, unit (n i)) {v : Direction} (hv : unit v) :
    |inner3 v (velocity (radius j k) n)| ≤ 32 := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (weight_radius_sum j k)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by norm_num))
  simp only [velocity, inner_sum_right, inner3_smul_right, Finset.sum_mul]
  refine abs_double fun i l => ?_
  rw [abs_mul, abs_of_nonneg (weight_nonneg ..), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pairNoise_le hv (hn i) (hn l) (radius_pos j i).le (radius_pos j l).le)
    (weight_nonneg ..)

private theorem amplitude_le {v : Direction} {D : ℝ}
    (h : ∀ i, |inner3 (n i) v| ≤ D) :
    |inner3 (amplitude n) v| ≤ (k : ℝ) * ((1/2)*D) := by
  rw [amplitude, inner_sum_left]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_card_nsmul _ _ ((1/2)*D) ?_).trans_eq (by simp)
  intro i _
  rw [inner3_smul_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  exact mul_le_mul_of_nonneg_left (h i) (by norm_num)

theorem amplitude_sq_le (hn : ∀ i, unit (n i)) :
    inner3 (amplitude n) (amplitude n) ≤ 32*(k : ℝ)^2 := by
  have h (i : Fin k) : |inner3 (n i) (amplitude n)| ≤ (k : ℝ)*((1/2)*1) := by
    rw [inner3_comm]
    exact amplitude_le fun l => inner3_bound (hn l) (inner3_self (hn i)).le
  refine (le_abs_self _).trans ((amplitude_le h).trans ?_)
  nlinarith [sq_nonneg (k : ℝ)]

theorem mixed_le (j : ℕ) (hn : ∀ i, unit (n i)) :
    |inner3 (amplitude n) (velocity (radius j k) n)| ≤ 32*(k : ℝ) := by
  refine (amplitude_le fun i => velocity_le j hn (hn i)).trans ?_
  linarith [Nat.cast_nonneg (α := ℝ) k]

end Hubbard.Sphere.Dyadic
