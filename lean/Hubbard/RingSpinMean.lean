module

public import Hubbard.RingGaussianVariance
public import Hubbard.RingReflection
public import Hubbard.SectorJensenSpin

/-!
# Cartesian spin correlations on the physical ring

Total spin conservation gives isotropy of the ordered two-point function.
The complete longitudinal row is the periodic variance divided by the
length. Reflection pairs opposite displacements, leaving one antipodal
term to control by clustering.
-/

@[expose] public section
noncomputable section
open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Line.RingSpinMean
open Fock Spin AuxPhysical AuxSplit CARTrace RingWindow
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Model) {L : ℕ}

theorem total_commutes (hh : p.h = 0) (a : Fin 3) :
    Commute (ringH p L) (M (annihilator (L := L)) Finset.univ a) := by
  have h (s : Spin) : Commute (ringH p L) (Sector.ladder annihilator s) := by
    rw [ringH, hh]
    exact Sector.ladder_H (car_chain L) _ _ _ s
  rw [M, Finset.sum_apply]
  fin_cases a
  · change Commute (ringH p L) (∑ i : Fin L, (1/2 : ℂ) •
      (Yangian.S annihilator i up + Yangian.S annihilator i down))
    rw [← Finset.smul_sum, Finset.sum_add_distrib]
    exact ((h up).add_right (h down)).smul_right _
  · change Commute (ringH p L) (∑ i : Fin L, (-Complex.I/2) •
      (Yangian.S annihilator i up - Yangian.S annihilator i down))
    rw [← Finset.smul_sum, Finset.sum_sub_distrib]
    exact ((h up).sub_right (h down)).smul_right _
  · rw [commute_iff_lie_eq]
    exact (smul_eq_zero.mp ((car_chain L).total_conservation .spin (Chain.ringBonds L)
      p.U p.μ p.h)).resolve_left Complex.I_ne_zero

private def turn (i : Fin L) (u a : Fin 3) :=
  if a = nextAxis u then S annihilator i (prevAxis u)
  else if a = prevAxis u then -S annihilator i (nextAxis u) else 0

private theorem turn_self (i : Fin L) (u : Fin 3) : turn i u u = 0 := by
  fin_cases u <;> rfl

private theorem turn_next (i : Fin L) (u : Fin 3) :
    turn i u (nextAxis u) = S annihilator i (prevAxis u) := by
  fin_cases u <;> rfl

private theorem turn_prev (i : Fin L) (u : Fin 3) :
    turn i u (prevAxis u) = -S annihilator i (nextAxis u) := by
  fin_cases u <;> rfl

private theorem pair_rotation (hh : p.h = 0) (i j : Fin L) (u a b : Fin 3) :
    ringExpect p (turn i u a * S annihilator j b + S annihilator i a * turn j u b) = 0 := by
  have rot (x : Fin L) (d : Fin 3) :
      ⁅M (annihilator (L := L)) Finset.univ u, S annihilator x d⁆ = Complex.I • turn x u d := by
    have hr : Rotates (M annihilator Finset.univ) (S annihilator x) :=
      M_rotates_bilinear (car_chain L) (Finset.mem_univ x) (Finset.mem_univ x)
    rw [Ring.lie_def]
    exact hr u d
  have h := gibbs_lie_of_commute (total_commutes (L := L) p hh u) p.β
    (S annihilator i a * S annihilator j b)
  rw [Yangian.lie_product, rot, rot, smul_mul_assoc, mul_smul_comm, ← smul_add] at h
  rw [Thermal.gibbs, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_div_assoc] at h
  exact (mul_eq_zero.mp h).resolve_left Complex.I_ne_zero

/-- Exact isotropy for all sites, with no distinctness condition. -/
theorem spin_pair (hh : p.h = 0) (i j : Fin L) (a b : Fin 3) :
    ringExpect p (S annihilator i a * S annihilator j b) =
      if a = b then ringExpect p (S annihilator i 2 * S annihilator j 2) else 0 := by
  have hprev (u : Fin 3) :
      ringExpect p (S annihilator i u * S annihilator j (prevAxis u)) = 0 := by
    have h := pair_rotation p hh i j u u (nextAxis u)
    rwa [turn_self, turn_next, zero_mul, zero_add] at h
  have hnext (u : Fin 3) :
      ringExpect p (S annihilator i u * S annihilator j (nextAxis u)) = 0 := by
    have h := pair_rotation p hh i j u u (prevAxis u)
    rw [turn_self, turn_prev, zero_mul, zero_add, mul_neg, ringExpect, Thermal.gibbs,
      mul_neg, Matrix.trace_neg, neg_div, neg_eq_zero] at h
    exact h
  have diag (u : Fin 3) :
      ringExpect p (S annihilator i (prevAxis u) * S annihilator j (prevAxis u)) =
      ringExpect p (S annihilator i (nextAxis u) * S annihilator j (nextAxis u)) := by
    have h := pair_rotation p hh i j u (nextAxis u) (prevAxis u)
    rw [turn_next, turn_prev, mul_neg, ← sub_eq_add_neg, ringExpect, Thermal.gibbs,
      mul_sub, Matrix.trace_sub, sub_div, sub_eq_zero] at h
    exact h
  fin_cases a <;> fin_cases b
  · exact diag 1
  · exact hnext 0
  · exact hprev 0
  · exact hprev 1
  · exact (diag 0).symm
  · exact hnext 1
  · exact hnext 2
  · exact hprev 2
  · rfl

variable {n : ℕ} [NeZero n]

def entry (n : ℕ) [NeZero n] (j : Fin (2*n)) :=
  ringExpect p (S annihilator (0 : Fin (2*n)) 2 * S annihilator j 2)

theorem entry_shift (n : ℕ) [NeZero n] (x : ℤ) :
    entry p n (x : Fin (2*n)) =
      ringExpect p (Gaussian.spinAt n 0 * Gaussian.spinAt n x) := by
  change ringExpect p (density annihilator .spin (0 : Fin (2*n)) *
    density annihilator .spin (x : Fin (2*n))) = _
  rw [← ringShift_expect p (place n 0), map_mul, ringShift_density, ringShift_density,
    zero_add, add_comm (x : Fin (2*n)), ← place_add, zero_add]
  rfl

theorem entry_neg (j : Fin (2*n)) : entry p n (-j) = entry p n j := by
  have h := RingReflection.expect_eq (0 : Fin (2*n)) p
    ((RingReflection.match_S 0 0 2).mul (RingReflection.match_S 0 j 2))
  rw [RingReflection.reflect_center, show RingReflection.reflect 0 j = -j by
    change (0 : Fin (2*n))+0-j = -j
    simp] at h
  exact h.symm

theorem full_eq_row (n : ℕ) [NeZero n] : (∑ j, entry p n j) = Gaussian.row p n := by
  rw [← sum_cast, Gaussian.row]
  exact Finset.sum_congr rfl fun x _ => entry_shift p n x

theorem full_error (hh : p.h = 0) (hn : 8 ≤ n) :
    ‖(∑ j, entry p n j) - (susceptibility p .spin : ℂ)‖ ≤ cost p / ((2*n:ℕ):ℝ) := by
  have h := Gaussian.variance_error p hh hn
  rw [Gaussian.variance_eq p hh, ← mul_sub, norm_mul, Complex.norm_natCast] at h
  rw [full_eq_row, le_div_iff₀ (by positivity : 0 < ((2*n:ℕ):ℝ)), mul_comm]
  exact h

/-- The sites at displacement zero and at the antipode occur just once. -/
theorem full_split (n : ℕ) [NeZero n] :
    (∑ j, entry p n j) = entry p n 0 +
      2 * (∑ r ∈ Finset.Ico 1 n, entry p n (r : Fin (2*n))) + entry p n (n : Fin (2*n)) := by
  let g := fun r : ℕ => entry p n (r : Fin (2*n))
  have hn := NeZero.pos n
  have hu : (∑ j, entry p n j) = ∑ r ∈ Finset.range (2*n), g r := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [g, Fin.cast_val_eq_self]
  have he : (∑ r ∈ Finset.Ico (n+1) (2*n), g r) = ∑ r ∈ Finset.Ico 1 n, g r := by
    have h := Finset.sum_Ico_reflect g 1 (m := n) (n := 2*n) (by omega)
    rw [show 2*n+1-n = n+1 by omega, Nat.add_sub_cancel] at h
    rw [← h]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_Ico] at hr
    unfold g
    rw [Nat.cast_sub (by omega : r ≤ 2*n), Fin.natCast_self, zero_sub, entry_neg]
  rw [hu, ← Finset.sum_range_add_sum_Ico g (show n+1 ≤ 2*n by omega), he,
    Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico g (show 1 ≤ n from hn),
    Finset.sum_range_one, two_mul (∑ r ∈ Finset.Ico 1 n, entry p n (r : Fin (2*n)))]
  simp only [g, Nat.cast_zero]
  abel

theorem opposite_bound (hh : p.h = 0) (n : ℕ) [NeZero n] :
    ‖entry p n (n : Fin (2*n))‖ ≤ 8 * seamRate p ^ n := by
  have hmem : Gaussian.spinAt n n ∈ evenSupp n {i : ℤ | 0+n ≤ i.natAbs} := by
    apply evenAlg_le
    refine density_even (i := place n n) ?_ .spin
    change 0+n ≤ (pos (addSite (2*n) (place n n))).natAbs
    rw [place_pos_end]
    simp
  have h := ring_cluster_even p (r := 0) (N := n) (NeZero.pos n)
    (evenAlg_le (Gaussian.spinAt_zero_mem n)) hmem
  have hz : ringExpect p (Gaussian.spinAt n 0) = 0 := Gaussian.spin_zero p hh _
  rw [ringCov, hz, zero_mul, sub_zero] at h
  rw [← Int.cast_natCast n, entry_shift, mul_comm (8:ℝ)]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (seamRate_pos p).le _))
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Gaussian.spinAt_norm n 0) (by norm_num))
    (Gaussian.spinAt_norm n n) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem opposite_error (hh : p.h = 0) (n : ℕ) [NeZero n] :
    ‖entry p n (n : Fin (2*n))‖ ≤ 16 * (1-seamRate p)⁻¹ / ((2*n:ℕ):ℝ) := by
  have hn := NeZero.pos n
  have hp := (seamRate_pos p).le
  have hs := (seamRate_lt_one p).le
  have hg := hasSum_geometric_of_lt_one hp (seamRate_lt_one p)
  have h : (n:ℝ) * seamRate p ^ n ≤ (1-seamRate p)⁻¹ := by
    calc
      _ = ∑ _ ∈ Finset.range n, seamRate p ^ n := by simp
      _ ≤ ∑ k ∈ Finset.range n, seamRate p ^ k :=
        Finset.sum_le_sum fun k hk => pow_le_pow_of_le_one hp hs (Finset.mem_range.mp hk).le
      _ ≤ _ := (hg.summable.sum_le_tsum _ (fun _ _ => pow_nonneg hp _)).trans_eq hg.tsum_eq
  rw [le_div_iff₀ (by positivity : 0 < ((2*n:ℕ):ℝ))]
  refine (mul_le_mul_of_nonneg_right (opposite_bound p hh n) (by positivity)).trans ?_
  push_cast
  linarith

def errorConstant := cost p + 16 * (1-seamRate p)⁻¹

theorem half_error (hh : p.h = 0) (hn : 8 ≤ n) :
    ‖entry p n 0 + 2 * (∑ r ∈ Finset.Ico 1 n, entry p n (r : Fin (2*n))) -
      (susceptibility p .spin : ℂ)‖ ≤ errorConstant p / ((2*n:ℕ):ℝ) := by
  rw [eq_sub_of_add_eq (full_split p n).symm, sub_right_comm, errorConstant, add_div]
  exact (norm_sub_le _ _).trans (add_le_add (full_error p hh hn) (opposite_error p hh n))

/-- Both finite sums recover the infinite susceptibility with the same constant. -/
theorem spin_mean_bounds (hh : p.h = 0) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) [NeZero n], 8 ≤ n →
      ‖(∑ j : Fin (2*n), ringExpect p (S annihilator 0 2 * S annihilator j 2)) -
          (susceptibility p .spin : ℂ)‖ ≤ C / ((2*n:ℕ):ℝ) ∧
      ‖ringExpect p (S annihilator (0 : Fin (2*n)) 2 * S annihilator 0 2) +
          2 * (∑ r ∈ Finset.Ico 1 n, ringExpect p
            (S annihilator 0 2 * S annihilator (r : Fin (2*n)) 2)) -
          (susceptibility p .spin : ℂ)‖ ≤ C / ((2*n:ℕ):ℝ) := by
  have hpos : 0 < 16 * (1-seamRate p)⁻¹ :=
    mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr (seamRate_lt_one p)))
  refine ⟨errorConstant p, add_pos (cost_pos p) hpos, ?_⟩
  intro n inst hn
  exact ⟨(full_error p hh hn).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right hpos.le) (by positivity)), half_error p hh hn⟩

/-- The same constant controls both sums simultaneously in all nine Cartesian components. -/
theorem spin_mean_bounds_axes (hh : p.h = 0) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) (hn : 8 ≤ n),
      letI : NeZero n := ⟨by omega⟩
      ∀ a b : Fin 3,
        ‖(∑ j : Fin (2*n), ringExpect p (S annihilator 0 a * S annihilator j b)) -
            (if a = b then (susceptibility p .spin : ℂ) else 0)‖ ≤ C / ((2*n:ℕ):ℝ) ∧
        ‖ringExpect p (S annihilator (0 : Fin (2*n)) a * S annihilator 0 b) +
            2 * (∑ r ∈ Finset.Ico 1 n, ringExpect p
              (S annihilator 0 a * S annihilator (r : Fin (2*n)) b)) -
            (if a = b then (susceptibility p .spin : ℂ) else 0)‖ ≤ C / ((2*n:ℕ):ℝ) := by
  obtain ⟨C, hC, hm⟩ := spin_mean_bounds p hh
  refine ⟨C, hC, ?_⟩
  intro n hn
  let _ : NeZero n := ⟨by omega⟩
  intro a b
  have he (j : Fin (2*n)) := spin_pair p hh 0 j a b
  simp_rw [he]
  by_cases hab : a = b
  · simp only [ite_eq_left hab]
    exact hm n hn
  · simp only [ite_eq_right hab, Finset.sum_const_zero, mul_zero, add_zero, sub_zero, norm_zero]
    constructor <;> positivity

end Hubbard.Line.RingSpinMean
