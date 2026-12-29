module

public import Hubbard.YangianProbe

/-!
# Bulk convergence at fixed relative positions

Averages range over every anchor in the interval. A term leaving the
interval has an error bounded by the same majorant at distance zero.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

variable (p : Model) {L N : ℕ} (i : ℕ) {x z : ℤ}

theorem probeTerm_interior (ha : 1+(N:ℤ) ≤ x) (ha' : x+1+N ≤ L)
    (hb : 1+(N:ℤ) ≤ x+z) (hb' : x+z+probeWidth i+N ≤ L) :
    ‖probeTerm p L i x z - probeLimit p i z‖ ≤ 48 * rate p ^ N := by
  let r := L-N
  have hx : probeFits L 0 x := by
    simp only [probeFits,width_zero,openSites,Finset.mem_Icc]; omega
  have hy : probeFits L i (x+z) := by
    simp only [probeFits,openSites,Finset.mem_Icc]; omega
  have h₁ := currentAt_localAt .spin x (r := r) (by rw [mem_box]; unfold r; omega)
    (by rw [mem_box]; unfold r; omega)
  have h₂ := boxProbe_localAt (L := r) (x := x+z) i (by rw [mem_box]; unfold r; omega)
    (by rw [mem_box]; unfold r; omega)
  rw [probeTerm, openProbe, openProbe, ite_eq_left hx, ite_eq_left hy, probeLimit_eq p i x,
    currentOp, ← boxProbe_limit, ← ofQuasi_mul, state_ofQuasi]
  have h := bulk_expect_error p (L := L) (N := N) (h₁.mul h₂) (by unfold r; omega)
    (mul_mem (currentAt_mem .spin x (by rw [mem_box]; omega) (by rw [mem_box]; omega)
      (Set.mem_Icc.mpr (by unfold r; omega)) (Set.mem_Icc.mpr (by unfold r; omega)))
      (boxProbe_mem i (by rw [mem_box]; omega) (by rw [mem_box]; omega)
        (Set.mem_Icc.mpr (by unfold r; omega)) (Set.mem_Icc.mpr (by unfold r; omega))))
    (by unfold r; omega)
  apply h.trans
  have hp := rate_pos p
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  change 12 * ‖currentAt .spin x r * boxProbe i (x+z) r‖ ≤ 48
  linarith [norm_mul_le_of_le (norm_currentAt .spin x r) (norm_boxProbe i r (x+z))]

theorem norm_openProbe (L i : ℕ) (x : ℤ) : ‖openProbe L i x‖ ≤ 2 := by
  unfold openProbe
  split
  · exact norm_boxProbe i L x
  · simp

theorem norm_lineProbe (i : ℕ) (x : ℤ) : ‖lineProbe i x‖ ≤ 2 := by
  rw [← boxProbe_limit]
  exact le_of_tendsto (boxProbe_local i x).quasi.tendsto_norm_ofQuasi
    (Eventually.of_forall fun L => norm_boxProbe i L x)

theorem norm_probeTerm (L : ℕ) (x z : ℤ) : ‖probeTerm p L i x z‖ ≤ 4 :=
  (norm_expect_le p L _ _).trans ((norm_mul_le_of_le (norm_openProbe L 0 x)
    (norm_openProbe L i (x+z))).trans_eq (by norm_num))

theorem norm_probeLimit (z : ℤ) : ‖probeLimit p i z‖ ≤ 4 := by
  rw [probeLimit_eq p i 0]
  exact (norm_state_apply_le p _).trans ((norm_mul_le_of_le (norm_currentOp .spin 0)
    (norm_lineProbe i _)).trans_eq (by norm_num))

def probeError (z : ℤ) (d : ℕ) := 48 * rate p ^ (d - (z.natAbs + probeWidth i))

theorem probeError_nonneg (z : ℤ) (d : ℕ) : 0 ≤ probeError p i z d := by
  have := rate_pos p
  unfold probeError
  positivity

theorem probeError_limit (z : ℤ) : Tendsto (probeError p i z) atTop (𝓝 0) := by
  simpa only [mul_zero] using!
    ((rate_tendsto p).comp (tendsto_sub_atTop_nat (z.natAbs + probeWidth i))).const_mul 48

theorem probeTerm_error (a : Fin L) (z : ℤ) :
    ‖probeTerm p L i (openPos a) z - probeLimit p i z‖ ≤ probeError p i z (edgeDist a) := by
  have h : 1 ≤ probeWidth i := le_max_right _ _
  unfold probeError
  by_cases hd : edgeDist a ≤ z.natAbs + probeWidth i
  · rw [Nat.sub_eq_zero_of_le hd,pow_zero,mul_one]
    apply (norm_sub_le _ _).trans
    linarith [norm_probeTerm p i L (openPos a) z, norm_probeLimit p i z]
  · unfold edgeDist at hd ⊢
    apply probeTerm_interior <;> unfold openPos <;> omega

theorem sum_probeError (z : ℤ) (L : ℕ) :
    (∑ a : Fin L, probeError p i z (edgeDist a)) ≤
      2 * ∑ k ∈ Finset.range L, probeError p i z k := by
  have h (a : Fin L) : probeError p i z (edgeDist a) ≤
      probeError p i z a.val + probeError p i z (L-1-a.val) := by
    unfold edgeDist
    rcases le_total a.val (L-1-a.val) with ha|ha
    · rw [min_eq_left ha]; exact le_add_of_nonneg_right (probeError_nonneg _ _ _ _)
    · rw [min_eq_right ha]; exact le_add_of_nonneg_left (probeError_nonneg _ _ _ _)
  refine (Finset.sum_le_sum (fun a _ => h a)).trans ?_
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (probeError p i z),
    Fin.sum_univ_eq_sum_range (fun k => probeError p i z (L-1-k)), Finset.sum_range_reflect,
    two_mul]

theorem probeAverage_limit (z : ℤ) :
    Tendsto (fun L => probeAverage p L i z) atTop (𝓝 (probeLimit p i z)) := by
  have ht := (probeError_limit p i z).cesaro_smul.const_mul 2
  rw [mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
  have hn : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have he : (L:ℂ) * probeLimit p i z = ∑ _ : Fin L, probeLimit p i z := by simp
  rw [probeAverage, div_sub' hn, he, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast,
    smul_eq_mul]
  refine (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans
    ((Finset.sum_le_sum fun a _ => probeTerm_error p i a z).trans (sum_probeError p i z L)))
      (Nat.cast_nonneg L)).trans ?_
  exact le_of_eq (by ring)

end Hubbard.Line
