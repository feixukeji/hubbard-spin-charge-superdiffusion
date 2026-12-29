module

public import Hubbard.TraceRankDecay
public import Hubbard.SphereDyadic
public import Hubbard.TraceScaleMoment
public import Hubbard.TraceColumn

/-!
# Fourth norm of the dyadic sum of centered logarithmic traces

At each radius the trace and the first-row stretch use the same flow.
The column logarithm gives a comparison with fourth norm of order `1/r`
after centering and scaling. Summing these errors costs a bounded amount,
so the shared-noise stretch estimate gives the square-root bound.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Hubbard.TraceBudget
open TraceBrownian TraceSystem TraceRank
open Finset (range)

namespace ClassDyadic

def stretchTerm (r : ℝ) (ω : Ω) : ℝ :=
  (Sphere.stretch (flow r 1 ω) - r^2/2) / r

def stretchSum (j k : ℕ) := ∑ i ∈ range k, stretchTerm (dyad j i)

theorem term_error :
    ∃ B > (0:ℝ), ∀ r : ℝ, 1 ≤ r →
      MemLp (f r 0 - stretchTerm r) 4 prob ∧
      lpNorm (f r 0 - stretchTerm r) 4 prob ≤ B / r := by
  obtain ⟨A, hA, ha⟩ := diff_four
  obtain ⟨C, hC, hc⟩ := column_stretch
  refine ⟨A+C, add_pos hA hC, fun r hr => ?_⟩
  have hr₀ := zero_lt_one.trans_le hr
  have ht : 1 ≤ r^2 := one_le_pow₀ hr
  obtain ⟨hu, hu'⟩ := ha (r^2) ht
  obtain ⟨hv, hv'⟩ := hc (r^2) ht
  let u := fun ω => diff (tail (r^2) ω)
  let v := fun ω => colLog (tail (r^2) ω) - Sphere.stretch (tail (r^2) ω)
  have he : f r 0 - stretchTerm r =ᵐ[prob] r⁻¹ • (u + v) := by
    filter_upwards [f_eq r 0] with ω hω
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, hω, stretchTerm,
      u, v, diff, sub_add_sub_cancel, tail_eq r hr₀.le, flow_one, traceLog, tr]
    rw [← sub_div, sub_sub_sub_cancel_right, inv_mul_eq_div]
  rw [memLp_congr_ae he, TraceLp.congr 4 he]
  refine ⟨(hu.add hv).const_smul _, ?_⟩
  rw [lpNorm_const_smul, coe_nnNorm, norm_inv, Real.norm_of_nonneg hr₀.le, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    ((lpNorm_add_le hu (by norm_num)).trans (add_le_add hu' hv')) hr₀.le

theorem sum_inv_dyad_le {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    (∑ i ∈ range k, (dyad j i)⁻¹) ≤ 1 := by
  have h : (2:ℝ) ≤ 2^j := by simpa [dyad] using dyad_ge hj 0
  have he (i : ℕ) : (dyad j i)⁻¹ = ((1/2:ℝ)^i) / 2^j := by
    rw [dyad, pow_add, mul_inv_rev, div_pow, one_pow, one_div, div_eq_mul_inv]
  simp_rw [he]
  rw [← Finset.sum_div, div_le_one (by positivity)]
  exact (sum_geometric_two_le k).trans h

theorem sum_error :
    ∃ B > (0:ℝ), ∀ j k : ℕ, 1 ≤ j →
      MemLp (dyadicSum j k - stretchSum j k) 4 prob ∧
      lpNorm (dyadicSum j k - stretchSum j k) 4 prob ≤ B := by
  obtain ⟨B, hB, hb⟩ := term_error
  refine ⟨B, hB, fun j k hj => ?_⟩
  have h (i : ℕ) := hb (dyad j i) ((by norm_num : (1:ℝ) ≤ 2).trans (dyad_ge hj i))
  rw [dyadicSum, stretchSum, ← Finset.sum_sub_distrib]
  refine ⟨memLp_finsetSum' _ (fun i _ => (h i).1), ?_⟩
  refine (lpNorm_sum_le (fun i _ => (h i).1) (by norm_num)).trans
    ((Finset.sum_le_sum (fun i _ => (h i).2)).trans ?_)
  simp only [div_eq_mul_inv, ← Finset.mul_sum]
  exact mul_le_of_le_one_right hB.le (sum_inv_dyad_le hj k)

end ClassDyadic

theorem dyadic_bound :
    ∃ C > (0:ℝ), ∀ j k : ℕ, 1 ≤ j → 1 ≤ k →
      lpNorm (dyadicSum j k) 4 prob ≤ C * Real.sqrt (k:ℝ) := by
  obtain ⟨A, hA, ha⟩ := Sphere.stretch_dyadic
  obtain ⟨B, hB, hb⟩ := ClassDyadic.sum_error
  refine ⟨B+A, add_pos hB hA, fun j k hj hk => ?_⟩
  obtain ⟨hm, he⟩ := hb j k hj
  have hs : lpNorm (ClassDyadic.stretchSum j k) 4 prob ≤ A * Real.sqrt (k:ℝ) := by
    have h := ha Sphere.e₀ Sphere.sqLen_e₀ j k hj hk
    rw [ClassDyadic.stretchSum, Finset.sum_fn]
    exact h
  have hsum := lpNorm_add_le hm (g := ClassDyadic.stretchSum j k) (by norm_num)
  rw [sub_add_cancel] at hsum
  rw [add_mul]
  exact hsum.trans (add_le_add (he.trans (le_mul_of_one_le_right hB.le
    (Real.one_le_sqrt.mpr (by exact_mod_cast hk)))) hs)

end Hubbard.TraceBudget
