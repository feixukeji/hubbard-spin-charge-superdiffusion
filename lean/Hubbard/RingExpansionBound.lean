module

public import Hubbard.RingExpansionBoundAlgebra

/-!
# Gibbs norm of a marked ring expansion

The same constant works for every parameter and every expansion. For an
atom the number of letters is bounded by its actual degree, hence by the
declared degree. Additivity of the cost then gives the estimate by the
triangle inequality in the physical periodic Gibbs norm.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line.RingMarked
open RingWindow (space_norm partitionRe partitionRe_pos)

variable (p : Model)

private theorem ringNorm_add_le {n : ℕ} (X Y : Chain.Space (2*n)) :
    ringNorm p (X+Y) ≤ ringNorm p X + ringNorm p Y := by
  have hp := partitionRe_pos p n
  have he (A : Chain.Space (2*n)) :
      ‖(RingWindow.read p n).symm A‖ = Real.sqrt (partitionRe p n) * ringNorm p A := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by unfold ringNorm; positivity)).mp
    rw [space_norm, LinearEquiv.apply_symm_apply, mul_pow, Real.sq_sqrt hp.le]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
  rw [mul_add, ← he, ← he, ← he, map_add]
  exact norm_add_le _ _

/-- Uniform in the parameter type and its value: the weights of a word
may encode any parameter-dependent restrictions on positions. -/
theorem expansion_bound_family (B : ℝ) (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) [NeZero n] {ι : Type} {d : ℕ} {c : ℝ}
      {F : ι → Chain.Space (2*n)}, Expansion p B true d c F → ∀ b,
        ringNorm p (F b) ≤ c * Real.exp (C * ((d : ℝ)+1)^2) * ((2*n:ℕ):ℝ)^(-3/2:ℝ) := by
  obtain ⟨C, hC, hword⟩ := ring_marked_word_bound p 6 B hB
  have hmono {k d : ℕ} (hk : k ≤ d) :
      Real.exp (C * ((k:ℝ)+1)^2) ≤ Real.exp (C * ((d:ℝ)+1)^2) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hk) _) _) hC.le
  refine ⟨C, hC, ?_⟩
  intro n inst ι d c F h b
  induction h with
  | zero => simp [ringNorm, ringExpect, Thermal.gibbs]
  | add _ _ ih ig =>
    rw [add_mul, add_mul]
    exact (ringNorm_add_le p _ _).trans (add_le_add ih ig)
  | mono h hd hc ih =>
    exact ih.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hc (hmono hd) (Real.exp_pos _).le (h.nonneg.trans hc)) (by positivity))
  | @atom d k A q t w ha hd hm hw =>
    obtain ⟨j, hj⟩ := hm rfl
    have hq (i : Fin k) : 0 < q i := (ha i).2.2.1
    have hk : k ≤ d := by
      calc
        k = ∑ _ : Fin k, (1:ℕ) := by simp
        _ ≤ ∑ i, q i := Finset.sum_le_sum fun i _ => hq i
        _ ≤ d := hd
    have hz (i : Fin k) (hi : q i = 1 ∨ i = j ∧ q i = 4) : ringExpect p (A i) = 0 := by
      apply (ha i).2.2.2.2.1
      rcases hi with hi | ⟨rfl, hi⟩
      · exact Or.inl hi
      · exact Or.inr ⟨hj, hi⟩
    have h₁ := hword n (NeZero.pos n) k A (fun i => CARTrace.evenAlg_le (ha i).1) (fun i => (ha i).2.1)
      q hq j ((ha j).2.2.2.1 hj) hz (w b) (hw b)
    rw [one_mul]
    exact h₁.trans (mul_le_mul_of_nonneg_right (hmono hk) (by positivity))

/-- A marked expansion gains three half powers of the physical length. -/
theorem expansion_bound (B : ℝ) (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) [NeZero n] (d : ℕ) (c : ℝ) (X : Chain.Space (2*n)),
      Expansion p B true d c (fun _ : Unit => X) →
        ringNorm p X ≤ c * Real.exp (C * ((d : ℝ)+1)^2) * ((2*n:ℕ):ℝ)^(-3/2:ℝ) := by
  obtain ⟨C, hC, h⟩ := expansion_bound_family p B hB
  exact ⟨C, hC, fun n _ _ _ _ hx => h n hx ()⟩

end Hubbard.Line.RingMarked
