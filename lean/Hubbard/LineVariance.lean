module

public import Hubbard.LineBulkDensity
public import Hubbard.LineSusceptibility

/-!
# Susceptibility as the open-chain variance per site

The field and channel are arbitrary. Connected covariances allow a
nonzero density. The sequence runs through every integer length. A bulk
site has the same limiting covariance with the total density.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Line

variable (p : Model) (q : Channel) {L : ℕ}

def openRow (i : Fin L) : ℝ :=
  (openCov p (density Fock.annihilator q i) (openDensity q L)).re

theorem openRow_bound (i : Fin L) :
    |openRow p q i - susceptibility p q| ≤ rowError p (edgeDist i) := by
  have he : susceptibility p q = (∑' x, densityPair p q x).re := by
    simp only [susceptibility, momentumPair, phase_zero_left, one_mul, pairAt,
      star_densityOp, translate_densityOp, zero_add, densityPair]
  rw [openRow, he, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (rowBulk_bound p q i)

theorem openRow_limit {ι : Type*} {l : Filter ι}
    {size : ι → ℕ} (i : ∀ n, Fin (size n))
    (h : Tendsto (fun n => edgeDist (i n)) l atTop) :
    Tendsto (fun n => openRow p q (i n)) l (𝓝 (susceptibility p q)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ ((rowError_tendsto p).comp h)
  exact fun n => (Real.norm_eq_abs _).le.trans (openRow_bound p q (i n))

/-- Pick the left central site when the length n+1 is even. -/
def middleSite (n : ℕ) : Fin (n+1) := ⟨n/2, by omega⟩

theorem edgeDist_middleSite : Tendsto (fun n => edgeDist (middleSite n)) atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [eventually_ge_atTop (2*m)] with n hn
  simp only [edgeDist, middleSite]
  omega

theorem middleRow_limit :
    Tendsto (fun n => openRow p q (middleSite n)) atTop (𝓝 (susceptibility p q)) :=
  openRow_limit p q middleSite edgeDist_middleSite

theorem openVariance_sum (L : ℕ) : openVariance p q L = ∑ i : Fin L, openRow p q i := by
  unfold openVariance
  conv_lhs =>
    enter [1, 2]
    unfold openDensity
  rw [openCov_sum_left, Complex.re_sum]
  rfl

lemma sum_edgeDist_le (L : ℕ) :
    (∑ i : Fin L, rowError p (edgeDist i)) ≤
      2 * ∑ k ∈ Finset.range L, rowError p k := by
  have h (i : Fin L) : rowError p (edgeDist i) ≤
      rowError p i.val + rowError p (L - 1 - i.val) := by
    rcases le_total i.val (L-1-i.val) with h | h
    · rw [edgeDist, min_eq_left h]
      exact le_add_of_nonneg_right (rowError_nonneg p _)
    · rw [edgeDist, min_eq_right h]
      exact le_add_of_nonneg_left (rowError_nonneg p _)
  apply (Finset.sum_le_sum (fun i _ => h i)).trans
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (rowError p),
    Fin.sum_univ_eq_sum_range (fun k => rowError p (L-1-k)), Finset.sum_range_reflect, two_mul]

theorem openVariance_bound (L : ℕ) :
    |openVariance p q L - (L:ℝ) * susceptibility p q| ≤
      2 * ∑ k ∈ Finset.range L, rowError p k := by
  have hc : (L:ℝ) * susceptibility p q = ∑ _ : Fin L, susceptibility p q := by simp
  rw [openVariance_sum, hc, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => openRow_bound p q i).trans (sum_edgeDist_le p L))

/-- Equation (chi) for the physical finite Hamiltonians on all open intervals.
No centering convention or parity restriction is needed. -/
theorem openVariance_limit :
    Tendsto (fun L : ℕ => openVariance p q L / L) atTop (𝓝 (susceptibility p q)) := by
  have ht := ((rowError_tendsto p).cesaro_smul).const_mul 2
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
  have hp : 0 < (L:ℝ) := by exact_mod_cast hL
  rw [Real.norm_eq_abs, div_sub' hp.ne', abs_div, abs_of_pos hp, smul_eq_mul]
  apply (div_le_div_of_nonneg_right (openVariance_bound p q L) hp.le).trans
  exact le_of_eq (by ring)

theorem middleRow_sub_variance_limit :
    Tendsto (fun n => openRow p q (middleSite n) - openVariance p q (n+1) / (↑(n+1 : ℕ):ℝ))
      atTop (𝓝 0) := by
  simpa only [sub_self, Function.comp_apply] using (middleRow_limit p q).sub
    ((openVariance_limit p q).comp (tendsto_add_atTop_nat 1))

end Hubbard.Line
