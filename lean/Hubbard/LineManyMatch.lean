module

public import Hubbard.LineManySplit

/-!
# Factorization along two equally ordered lists of centred blocks
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open CARTrace

variable {p : Model} {w n l : ℕ} {M P : ℝ} {x y : Block p w M}
    {U V : ChainAlg} {X Y : Fin l → Block p w M}

theorem peel (hn : 0 < n)
    (hu : U ∈ alg annihilate (Set.Ioi (x.c + 3*w + 2*n - 1)))
    (hv : V ∈ alg annihilate (Set.Ioi (y.c + 3*w + 2*n - 1)))
    (hu' : ‖U‖ ≤ P) (hv' : ‖V‖ ≤ P) :
    ‖state p (star (x.op * U) * (y.op * V))‖ ≤
      ‖state p (star x.op * y.op)‖ * ‖state p (star U * V)‖ +
        rate p ^ n * (2 * (M*M) * (P*P)) := by
  rcases le_total (x.c + 2*w + n) y.c with h|h
  · exact (isolated_bound hn h hu hv hu' hv').trans (le_add_of_nonneg_left (by positivity))
  rcases le_total (y.c + 2*w + n) x.c with g|g
  · have he : ‖state p (star (x.op * U) * (y.op * V))‖ =
        ‖state p (star (y.op * V) * (x.op * U))‖ := by
      rw [← norm_star (state p _), ← state_star, star_mul, star_star]
    rw [he]
    exact (isolated_bound hn g hv hu hv' hu').trans (le_add_of_nonneg_left (by positivity))
  exact matched_bound hn g h hu hv hu' hv'

theorem word_match (hM : 1 ≤ M) (hn : 0 < n) (hx : Spaced n X) (hy : Spaced n Y) :
    ‖state p (star (word X) * word Y)‖ ≤
      (∏ i, ‖state p (star (X i).op * (Y i).op)‖) +
        (l:ℝ)*2*M^(2*l)*rate p^n := by
  have h₀ := zero_le_one.trans hM
  have hp := rate_pos p
  induction l with
  | zero => simp [word_empty]
  | succ l ih =>
    rw [word_succ X, word_succ Y, Fin.prod_univ_succ]
    have hs := peel hn hx.tail_mem hy.tail_mem (norm_word _) (norm_word _)
    have he : ‖state p (star (X 0).op * (Y 0).op)‖ ≤ M*M :=
      (norm_state_apply_le p _).trans
        (norm_mul_le_of_le (by rw [norm_star]; exact (X 0).bound) (Y 0).bound)
    refine hs.trans ((add_le_add (mul_le_mul_of_nonneg_left (ih hx.tail hy.tail)
      (norm_nonneg _)) le_rfl).trans ?_)
    rw [mul_add,add_assoc]
    refine add_le_add le_rfl ((add_le_add (mul_le_mul_of_nonneg_right he
      (by positivity : 0 ≤ (l:ℝ)*2*M^(2*l)*rate p^n)) le_rfl).trans_eq ?_)
    rw [Nat.cast_succ, Nat.mul_succ, pow_add,pow_mul]
    ring

theorem word_mean (hn : 0 < n) (hl : 0 < l) (hx : Spaced n X) :
    ‖state p (word X)‖ ≤ rate p ^ n * (2 * M^l) := by
  cases l with
  | zero => omega
  | succ l =>
    have hM := (norm_nonneg _).trans (X 0).bound
    have hp := rate_pos p
    have h := chainCov_cluster p (k := (X 0).c + w) (N := n)
      (evenAlg_le ((X 0).left_mem le_rfl)) hx.tail_mem
      (Or.inl ⟨Set.Subset.rfl, Set.Ioi_subset_Ioi (by omega)⟩)
    rw [chainCov, (X 0).centred, zero_mul, sub_zero] at h
    rw [word_succ, pow_succ', ← mul_assoc 2]
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (X 0).bound (by norm_num)) (norm_word _)
      (norm_nonneg _) (by positivity)) (by positivity))

theorem word_cov (hM : 1 ≤ M) (hn : 0 < n) (hl : 0 < l)
    (hx : Spaced n X) (hy : Spaced n Y) :
    ‖chainCov p (star (word X)) (word Y)‖ ≤
      (∏ i, ‖state p (star (X i).op * (Y i).op)‖) +
        (l+2:ℝ)*2*M^(2*l)*rate p^n := by
  rw [chainCov]
  have hm : ‖state p (star (word X)) * state p (word Y)‖ ≤ ‖state p (word X)‖ * M^l := by
    rw [norm_mul, state_star,norm_star]
    exact mul_le_mul_of_nonneg_left ((norm_state_apply_le p _).trans (norm_word Y)) (norm_nonneg _)
  refine (norm_sub_le _ _).trans ((add_le_add (word_match hM hn hx hy) hm).trans ?_)
  · rw [add_assoc]
    refine add_le_add le_rfl ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (word_mean hn hl hx) (pow_nonneg (zero_le_one.trans hM) l))).trans ?_)
    have hp := rate_pos p
    have h₀ := zero_le_one.trans hM
    rw [mul_comm 2 l,pow_mul]
    nlinarith only [show 0 ≤ (M^l)^2 * rate p^n by positivity]

end Hubbard.Line.Many