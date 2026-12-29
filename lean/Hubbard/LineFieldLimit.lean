module

public import Hubbard.LineFieldShift

/-!
# The infinite-chain density as a function of the applied field

Every bulk site and the spatial average over an open chain converge to
the same thermodynamic density. Both statements hold for all real
fields. The finite-size errors are controlled by the distance to each
end of the interval.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Hubbard.Line
open Fock

variable (p : Model) (q : Channel) {L : ℕ}

/-- Local thermodynamic mean before changing physical units. -/
def bulkMean : ℝ := (state p (densityOp q 0)).re

theorem siteMean_error (i : Fin L) :
    |(openExpect p (density annihilator q i)).re - bulkMean p q| ≤
      24 * rate p ^ edgeDist i := by
  have h : state p (densityOp q (openPos i)) = state p (densityOp q 0) := by
    simpa only [translate_densityOp, zero_add] using state_translate p (openPos i) (densityOp q 0)
  rw [openMatch_expect p (openMatch_density q i), bulkMean, ← h, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (bulk_density_error p q
    (by unfold openPos edgeDist; omega) (by unfold openPos edgeDist; omega))

theorem middleMean_limit :
    Tendsto (fun n => (openExpect p (density annihilator q (middleSite n))).re)
      atTop (𝓝 (bulkMean p q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht := ((rate_tendsto p).comp edgeDist_middleSite).const_mul 24
  rw [mul_zero] at ht
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    (Real.norm_eq_abs _).le.trans (siteMean_error p q (middleSite n))) ht

theorem meanDensity_bound (L : ℕ) :
    |(openExpect p (openDensity q L)).re - (L:ℝ) * bulkMean p q| ≤
      2 * ∑ k ∈ Finset.range L, 24 * rate p ^ k := by
  let E := fun k : ℕ => 24 * rate p ^ k
  have hn (k : ℕ) : 0 ≤ E k := mul_nonneg (by norm_num) (pow_nonneg (rate_pos p).le k)
  have h (i : Fin L) : E (edgeDist i) ≤ E i.val + E (L-1-i.val) := by
    rcases le_total i.val (L-1-i.val) with hi | hi
    · rw [edgeDist, min_eq_left hi]
      exact le_add_of_nonneg_right (hn _)
    · rw [edgeDist, min_eq_right hi]
      exact le_add_of_nonneg_left (hn _)
  have he : (L:ℝ) * bulkMean p q = ∑ _ : Fin L, bulkMean p q := by simp
  rw [openDensity, openExpect_sum, Complex.re_sum, he, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => (siteMean_error p q i).trans (h i)).trans ?_)
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range E,
    Fin.sum_univ_eq_sum_range (fun k => E (L-1-k)), Finset.sum_range_reflect, two_mul]

theorem averageMean_limit :
    Tendsto (fun L : ℕ => (openExpect p (openDensity q L)).re / L) atTop (𝓝 (bulkMean p q)) := by
  have h := (rate_tendsto p).const_mul 24
  rw [mul_zero] at h
  have ht := h.cesaro_smul.const_mul 2
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  rw [Real.norm_eq_abs, div_sub' hp.ne', abs_div, abs_of_pos hp, smul_eq_mul]
  apply (div_le_div_of_nonneg_right (meanDensity_bound p q L) hp.le).trans
  exact le_of_eq (by ring)

variable (a : ℝ)

/-- Density of the infinite Gibbs state for the field-shifted Hamiltonian,
in the units of the applied perturbation. -/
def fieldDensity (f : ℝ) : ℝ := a * bulkMean (p.fieldShift q a f) q

def middleMeanField (n : ℕ) (f : ℝ) : ℝ :=
  fieldMean p q a (density annihilator q (middleSite n)) f

def averageMeanField (L : ℕ) (f : ℝ) : ℝ :=
  fieldMean p q a (openDensity q L) f / L

theorem middleMeanField_limit (f : ℝ) :
    Tendsto (fun n => middleMeanField p q a n f) atTop (𝓝 (fieldDensity p q a f)) := by
  simp only [middleMeanField, fieldMean_eq, fieldDensity]
  exact (middleMean_limit (p.fieldShift q a f) q).const_mul a

theorem averageMeanField_limit (f : ℝ) :
    Tendsto (fun L => averageMeanField p q a L f) atTop (𝓝 (fieldDensity p q a f)) := by
  simp only [averageMeanField, fieldMean_eq, fieldDensity, mul_div_assoc]
  exact (averageMean_limit (p.fieldShift q a f) q).const_mul a

end Hubbard.Line

