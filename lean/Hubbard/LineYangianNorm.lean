module

public import Hubbard.LineYangianFour

/-!
# Square-root volume estimate for the Yangian test vector

The bound on each row of the Gram matrix comes from an injection of the
length differences into the full integer line. It is uniform in the row
and in the number of columns.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line

variable (p : Model) {R : ℕ}

theorem sum_bandRate_differences (i n : ℕ) :
    (∑ j ∈ Finset.range n, bandRate p ^ ((↑(i+1:ℕ):ℤ)-(j+1:ℕ)).natAbs) ≤ bandMass p := by
  let d (j : ℕ) : ℤ := (i+1:ℕ) - (j+1:ℕ)
  have hd : Function.Injective d := by intro x y h; unfold d at h; omega
  have hp := bandRate_pos p
  have h := (hasSum_bandRate p).summable.sum_le_tsum
    ((Finset.range n).image d) (fun _ _ => by positivity)
  rw [(hasSum_bandRate p).tsum_eq,Finset.sum_image hd.injOn] at h
  exact h

theorem yangianC_row (w : ℕ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) (i n : ℕ) :
    (∑ j ∈ Finset.range n,
      ‖inner ℂ (w (i+1) • yangianC p (i+1)) (w (j+1) • yangianC p (j+1))‖) ≤
        bandMass p * bandMass p * crossCost p := by
  have hm := bandMass_pos p
  have hc := crossCost_pos p
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sum_bandRate_differences p i n) hm.le) hc.le)
  rw [Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [inner_smul_left,inner_smul_right,norm_mul,norm_mul,RCLike.norm_conj]
  exact (mul_le_of_le_one_left (by positivity) (hw _)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (hw _)).trans (yangianC_pair p _ _))

theorem norm_yangianC_sum_sq (w : ℕ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, w (i+1) • yangianC p (i+1)‖ ^ 2 ≤
      n * (bandMass p * bandMass p * crossCost p) := by
  let x := ∑ i ∈ Finset.range n, w (i+1) • yangianC p (i+1)
  have he : ‖x‖ ^ 2 = ‖inner ℂ x x‖ := by
    rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_norm]
  change ‖x‖ ^ 2 ≤ _
  rw [he]
  unfold x
  rw [sum_inner]
  refine (norm_sum_le _ _).trans ?_
  conv_rhs =>
    rw [← Finset.card_range n,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro i _
  rw [inner_sum]
  exact (norm_sum_le _ _).trans (yangianC_row p w hw i n)

def cutYBound : ℝ := Real.sqrt (2 * (bandMass p * bandMass p * crossCost p)) +
  ‖(1:ℂ) / (p.U:ℂ)‖ * ‖lineCurrent p .spin 0‖

theorem cutYBound_pos : 0 < cutYBound p := by
  have hm := bandMass_pos p
  have hc := crossCost_pos p
  unfold cutYBound
  positivity

/-- The Section 4 norm estimate for the actual smooth cutoff. -/
theorem norm_cutY (hR : 0 < R) :
    ‖cutY p R‖ ≤ cutYBound p * Real.sqrt R := by
  have hm := bandMass_pos p
  have hc := crossCost_pos p
  have h1 : 1 ≤ Real.sqrt R := Real.one_le_sqrt.mpr (by exact_mod_cast hR)
  rw [cutY,yangianY,cutYBound,add_mul,yangianCutoff_one hR hR]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact (norm_yangianC_sum_sq p _ (norm_yangianCutoff R) (2*R)).trans_eq
      (by push_cast; ring)
  · rw [norm_smul]
    exact le_mul_of_one_le_right (by positivity) h1

end Hubbard.Line