module

public import Hubbard.LineManyMatch

/-!
# Summing the relative translation of two separated words

Within a box the error is estimated by the ordered matching argument.
Outside it, the whole words are separated by a gap growing with the
translation. The cost of that tail is the same for all coefficients.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many

variable {p : Model} {w n l D B : ℕ} {M : ℝ}
    {X Y : Fin l → Block p w M}

/-- Contribution from the ordered pairs, including the relative translation. -/
def pairs (X Y : Fin l → Block p w M) (z : ℤ) : ℝ :=
  ∏ i, ‖state p (star (X i).op * translate z (Y i).op)‖

theorem pairs_nonneg (X Y : Fin l → Block p w M) (z : ℤ) : 0 ≤ pairs X Y z :=
  Finset.prod_nonneg fun _ _ => norm_nonneg _

def rowError (p : Model) (M : ℝ) (l n D : ℕ) : ℝ :=
  ((l+2:ℝ)*2*M^(2*l)*rate p^n) *
    (((1-rate p)⁻¹ + D) + ((1-rate p)⁻¹ + D) - 1)

theorem rowError_nonneg (p : Model) (M : ℝ) (l n D : ℕ) : 0 ≤ rowError p M l n D := by
  have hp := rate_pos p
  have h := (hasSum_interval_rate p D).tsum_eq
  rw [rowError, ← h, mul_comm 2 l, pow_mul]
  exact mul_nonneg (by positivity) (tsum_nonneg fun _ => pow_nonneg hp.le _)

theorem word_kernel (hM : 1 ≤ M) (hn : 0 < n) (hl : 0 < l)
    (hx : Spaced n X) (hy : Spaced n Y)
    (hx' : ∀ i, (X i).c.natAbs + w ≤ B) (hy' : ∀ i, (Y i).c.natAbs + w ≤ B)
    (hD : 2*B+n ≤ D) (z : ℤ) :
    ‖pairAt p (word X) (word Y) z‖ ≤ pairs X Y z +
      ((l+2:ℝ)*2*M^(2*l)*rate p^n) * rate p^(z.natAbs-D) := by
  have hp := rate_pos p
  have h₀ := zero_le_one.trans hM
  rcases le_total z.natAbs D with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero,mul_one,pairAt,← word_shift]
    exact word_cov hM hn hl hx (hy.shift z)
  · refine le_trans ?_ (le_add_of_nonneg_left (pairs_nonneg ..))
    have hg := chainCov_translate_cluster p (star_mem (word_box hx')) (word_box hy') z
      (n+(z.natAbs-D)) (Or.inr (by omega))
    rw [norm_star,pow_add] at hg
    refine hg.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (norm_word X) (by norm_num))
        (norm_word Y) (norm_nonneg _) (by positivity)) (by positivity)).trans ?_)
    rw [mul_comm 2 l, pow_mul]
    calc
      _ = (1:ℝ)*2*(M^l)^2*rate p^n * rate p^(z.natAbs-D) := by ring
      _ ≤ _ := by gcongr; linarith

theorem momentum_word (hM : 1 ≤ M) (hn : 0 < n) (hl : 0 < l)
    (hx : Spaced n X) (hy : Spaced n Y)
    (hx' : ∀ i, (X i).c.natAbs + w ≤ B) (hy' : ∀ i, (Y i).c.natAbs + w ≤ B)
    (hD : 2*B+n ≤ D) (hs : Summable (pairs X Y)) (k : ℝ) :
    ‖momentumPair p k (word X) (word Y)‖ ≤
      (∑' z : ℤ, pairs X Y z) + rowError p M l n D := by
  have h := (hasSum_interval_rate p D).mul_left ((l+2:ℝ)*2*M^(2*l)*rate p^n)
  have hp := summable_phase_mul k (summable_word hx' hy')
  refine (norm_tsum_le_tsum_norm hp.norm).trans ?_
  rw [rowError, ← h.tsum_eq, ← hs.tsum_add h.summable]
  refine hp.norm.tsum_le_tsum (fun z => ?_) (hs.add h.summable)
  rw [norm_mul,norm_phase,one_mul]
  exact word_kernel hM hn hl hx hy hx' hy' hD z

end Hubbard.Line.Many