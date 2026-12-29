module

public import Hubbard.LineManyOuter
public import Hubbard.LineManyWord

/-!
# Two-sided matching and its tails in the physical momentum seminorm
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
open CARTrace

variable {p : Model} {n m D L : ℕ} {M K : ℝ} {d : Fin m → Bool}
  {X Y : Fin m → Block p 1 M} {A B : ChainAlg}

def outerPairs (X Y : Fin m → Block p 1 M) (A B : ChainAlg) (z : ℤ) : ℝ :=
  pairs X Y z * ‖state p (star A * translate z B)‖

theorem outer_kernel (hM : 1 ≤ M) (hn : 0 < n) (hx : Outer n d X A) (hy : Outer n d Y B)
    (hx' : word X * A ∈ alg annihilate (box L : Set ℤ))
    (hy' : word Y * B ∈ alg annihilate (box L : Set ℤ)) (hD : 2*L+n ≤ D) (z : ℤ) :
    ‖pairAt p (word X * A) (word Y * B) z‖ ≤ outerPairs X Y A B z +
      (((m+1:ℕ)+2:ℝ)*2*M^(2*(m+1))*rate p^n) * rate p^(z.natAbs-D) := by
  have hp := rate_pos p
  have h₀ := zero_le_one.trans hM
  rcases le_total z.natAbs D with h|h
  · rw [Nat.sub_eq_zero_of_le h,pow_zero,mul_one,pairAt,map_mul,← word_shift]
    exact outer_cov hM hn hx (hy.shift z)
  · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (pairs_nonneg ..) (norm_nonneg _)))
    have hg := chainCov_translate_cluster p (star_mem hx') hy' z
      (n+(z.natAbs-D)) (Or.inr (by omega))
    rw [norm_star,pow_add] at hg
    refine hg.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left hx.norm (by norm_num))
        hy.norm (norm_nonneg _) (by positivity)) (by positivity)).trans ?_)
    rw [mul_comm 2 (m+1), pow_mul]
    calc
      _ = (1:ℝ)*2*(M^(m+1))^2*rate p^n * rate p^(z.natAbs-D) := by ring
      _ ≤ _ := by gcongr; linarith

theorem outer_momentum (hM : 1 ≤ M) (hn : 0 < n) (hx : Outer n d X A) (hy : Outer n d Y B)
    (hx' : word X * A ∈ alg annihilate (box L : Set ℤ))
    (hy' : word Y * B ∈ alg annihilate (box L : Set ℤ)) (hD : 2*L+n ≤ D)
    (hs : Summable (outerPairs X Y A B)) (k : ℝ) :
    Summable (pairAt p (word X * A) (word Y * B)) ∧
    ‖momentumPair p k (word X * A) (word Y * B)‖ ≤
      (∑' z : ℤ, outerPairs X Y A B z) + rowError p M (m+1) n D := by
  have h := (hasSum_interval_rate p D).mul_left (((m+1:ℕ)+2:ℝ)*2*M^(2*(m+1))*rate p^n)
  have hk := outer_kernel hM hn hx hy hx' hy' hD
  have ht := Summable.of_norm_bounded (hs.add h.summable) hk
  have hp := summable_phase_mul k ht
  refine ⟨ht,(norm_tsum_le_tsum_norm hp.norm).trans ?_⟩
  rw [rowError, ← h.tsum_eq, ← hs.tsum_add h.summable]
  refine hp.norm.tsum_le_tsum (fun z => ?_) (hs.add h.summable)
  rw [norm_mul,norm_phase,one_mul]
  exact hk z

theorem many_outer {β : Type*} {s : Finset β} {X : β → Fin m → Block p 1 M}
    {A : β → ChainAlg} (hM : 1 ≤ M) (hn : 0 < n) (hD : 2*L+n ≤ D)
    (hX : ∀ b ∈ s, Outer n d (X b) (A b))
    (hbox : ∀ b ∈ s, word (X b) * A b ∈ alg annihilate (box L : Set ℤ))
    (hrow : ∀ b ∈ s, (∀ a ∈ s, Summable (outerPairs (X b) (X a) (A b) (A a))) ∧
      (∑ a ∈ s, ∑' z, outerPairs (X b) (X a) (A b) (A a) z) ≤ K)
    (f : β → ℂ) (k : ℝ) :
    momentumNorm p k (∑ b ∈ s, f b • (word (X b) * A b))^2 ≤
      (K + s.card * rowError p M (m+1) n D) * ∑ b ∈ s, ‖f b‖^2 := by
  have h b hb a ha := outer_momentum hM hn (hX b hb) (hX a ha)
    (hbox b hb) (hbox a ha) hD ((hrow b hb).1 a ha) k
  refine schur_at p k s f (fun b => word (X b) * A b) (fun b hb a ha => (h b hb a ha).1) ?_
  intro b hb
  refine (Finset.sum_le_sum (fun a ha => (h b hb a ha).2)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  exact add_le_add (hrow b hb).2 le_rfl

end Hubbard.Line.Many