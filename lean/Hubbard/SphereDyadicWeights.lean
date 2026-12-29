module

public import Hubbard.SphereProcess
public import Hubbard.SphereFourth

/-!
# Summable coefficients for the dyadic correction

Each row of the kernel is dominated on either side of the diagonal by
a geometric progression. Removing a factor of a radius then gives a
bound on the entire double sum, independent of the number of scales.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Sphere.Dyadic
open Finset

def radius (j k : ℕ) (i : Fin k) : ℝ := 2^(j+i.val)

def weight (a b : ℝ) := 1 / (8*(a^2+b^2))
def kernel (a b : ℝ) := weight a b * (a*b)

theorem weight_nonneg (a b : ℝ) : 0 ≤ weight a b := by unfold weight; positivity

theorem weight_comm (a b : ℝ) : weight a b = weight b a := by
  unfold weight
  rw [add_comm]

theorem kernel_comm (a b : ℝ) : kernel a b = kernel b a := by
  rw [kernel, kernel, weight_comm, mul_comm a b]

theorem kernel_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ kernel a b :=
  mul_nonneg (weight_nonneg ..) (mul_nonneg ha hb)

private theorem kernel_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : kernel a b ≤ b/a := by
  rw [kernel, weight, one_div, inv_mul_eq_div]
  refine (div_le_div_of_nonneg_left (mul_pos ha hb).le (sq_pos_of_pos ha)
    (by nlinarith [sq_nonneg a, sq_nonneg b] : a^2 ≤ 8*(a^2+b^2))).trans_eq ?_
  field_simp

variable {k : ℕ} (j : ℕ)

theorem one_le_radius (i : Fin k) : 1 ≤ radius j k i := one_le_pow₀ (by norm_num)

theorem radius_pos (i : Fin k) : 0 < radius j k i := zero_lt_one.trans_le (one_le_radius j i)

private theorem ratio {i l : Fin k} (h : i ≤ l) :
    radius j k i / radius j k l = (1/2 : ℝ)^(l.val-i.val) := by
  have he : radius j k l = radius j k i * 2^(l.val-i.val) := by
    unfold radius
    rw [← pow_add, show j+i.val+(l.val-i.val) = j+l.val by omega]
  rw [he, div_pow, one_pow]
  have := radius_pos j i
  field_simp

private theorem geom {s : Finset (Fin k)} {f : Fin k → ℝ} (p : Fin k → ℕ)
    (hp : Set.InjOn p ↑s) (hf : ∀ i ∈ s, f i ≤ (1/2 : ℝ)^(p i)) :
    ∑ i ∈ s, f i ≤ 2 := by
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have h : ∑ d ∈ s.image p, (1/2 : ℝ)^d ≤ 2 :=
    (hg.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
      (by rw [hg.tsum_eq]; norm_num)
  rw [sum_image hp] at h
  exact (sum_le_sum hf).trans h

theorem sum_inv_radius (k : ℕ) : ∑ i, 1 / radius j k i ≤ 2 := by
  refine geom (fun i => j+i.val) ?_ ?_
  · intro a _ b _ h
    exact Fin.ext (Nat.add_left_cancel h)
  · intro i _
    simp [radius]

theorem kernel_row (i : Fin k) :
    ∑ l, kernel (radius j k i) (radius j k l) ≤ 4 := by
  rw [← sum_filter_add_sum_filter_not univ (fun l => l ≤ i)]
  refine (add_le_add (geom (fun l => i.val-l.val) ?_ ?_)
    (geom (fun l => l.val-i.val) ?_ ?_)).trans (by norm_num)
  · intro a ha b hb h
    dsimp only at h
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega
  · intro l hl
    exact (kernel_le (radius_pos j i) (radius_pos j l)).trans_eq (ratio j (mem_filter.mp hl).2)
  · intro a ha b hb h
    dsimp only at h
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega
  · intro l hl
    rw [kernel_comm]
    exact (kernel_le (radius_pos j l) (radius_pos j i)).trans_eq
      (ratio j (le_of_not_ge (mem_filter.mp hl).2))

theorem kernel_sum (k : ℕ) :
    ∑ i, ∑ l, kernel (radius j k i) (radius j k l) ≤ (k : ℝ)*4 := by
  simpa using (sum_le_sum (s := univ) fun i _ => kernel_row (k := k) j i)

private theorem weight_right (k : ℕ) :
    ∑ i, ∑ l, weight (radius j k i) (radius j k l) * radius j k l ≤ 8 := by
  calc
    _ = ∑ i, (∑ l, kernel (radius j k i) (radius j k l)) / radius j k i := by
      refine sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div]
      refine sum_congr rfl fun l _ => ?_
      have := radius_pos j i
      unfold kernel
      field_simp
    _ ≤ ∑ i, 4 * (1 / radius j k i) := by
      refine sum_le_sum fun i _ => ?_
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (kernel_row j i) (radius_pos j i).le
    _ ≤ 8 := by rw [← Finset.mul_sum]; linarith [sum_inv_radius j k]

theorem weight_sum (k : ℕ) :
    ∑ i, ∑ l, weight (radius j k i) (radius j k l) ≤ 8 := by
  refine le_trans ?_ (weight_right j k)
  exact sum_le_sum fun i _ => sum_le_sum fun l _ =>
    le_mul_of_one_le_right (weight_nonneg ..) (one_le_radius j l)

theorem weight_radius_sum (k : ℕ) :
    ∑ i, ∑ l, weight (radius j k i) (radius j k l) * (radius j k i + radius j k l) ≤ 16 := by
  simp only [mul_add, sum_add_distrib]
  refine (add_le_add ?_ (weight_right j k)).trans (by norm_num : (8:ℝ)+8 ≤ 16)
  rw [sum_comm]
  refine le_trans ?_ (weight_right j k)
  exact (sum_congr rfl fun i _ => sum_congr rfl fun l _ => by rw [weight_comm]).le

end Hubbard.Sphere.Dyadic
