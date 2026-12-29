module

public import Hubbard.RingCumulantMoment
public import Hubbard.CumulantLow

/-!
# The Gaussian pair recursion with a quantitative remainder

For a moment of order k+2 the distinguished factor can have exactly
one partner in k+1 ways. All other surviving blocks consume at least
three labels, freeing one fewer centre for each even order.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Cumulant Finset RingWindow

variable (p : Model) {n R : ℕ} {B : ℝ}
  {A : Chain.Space (2*n)} {X : ℤ → Chain.Space (2*n)}

theorem ring_pair_part (k : ℕ) (Y : Chain.Space (2*n)) (hc : ringExpect p A = 0) :
    (∑ T ∈ (univ : Finset (Fin (k+1))).powerset with T.card = 1,
      ordered (ringExpect p) A (fun _ => Y) T * ringExpect p (Y^(k+1-T.card))) =
      (k+1:ℕ) * (ringExpect p (A*Y) * ringExpect p (Y^k)) := by
  have hs : ((univ : Finset (Fin (k+1))).powerset.filter (fun T => T.card = 1)) =
      (univ : Finset (Fin (k+1))).powersetCard 1 := by
    ext T
    rw [mem_filter,mem_powerset,mem_powersetCard]
  rw [hs]
  refine (sum_congr rfl (g := fun _ => ringExpect p (A*Y) * ringExpect p (Y^k))
    (fun T ht => ?_)).trans ?_
  · obtain ⟨i,rfl⟩ := card_eq_one.mp (mem_powersetCard.mp ht).2
    rw [ordered_one hc,card_singleton,Nat.add_sub_cancel]
  · rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_one_right,nsmul_eq_mul]

theorem ring_pair_remainder (hn : 0 < n) (h : RingFamily p R B A X) (k : ℕ) :
    let Y := ∑ x ∈ offsets n, X x
    ‖ringExpect p (Y^(k+2)) - (k+1:ℕ) * ringExpect p (Y^2) * ringExpect p (Y^k)‖ ≤
      ringMomentCost p R B (k+2) * ((2*n:ℕ):ℝ)^((k+1)/2) := by
  intro Y
  let U := (univ : Finset (Fin (k+1))).powerset
  let F := fun T : Finset (Fin (k+1)) =>
    ordered (ringExpect p) A (fun _ => Y) T * ringExpect p (Y^(k+1-T.card))
  have he : ringExpect p (Y^(k+2)) - (k+1:ℕ) * ringExpect p (Y^2) * ringExpect p (Y^k) =
      ((2*n:ℕ):ℂ) * ∑ T ∈ U with ¬ T.card = 1, F T := by
    have h₂ : ringExpect p (Y^2) = ((2*n:ℕ):ℂ) * ringExpect p (A * Y) := by
      simpa only [pow_one] using h.translate 1
    have h₁ : ringExpect p (Y^(k+2)) = ((2*n:ℕ):ℂ) * ∑ T ∈ U, F T := by
      rw [h.translate,ring_reconstruct p (k+1) A Y]
    rw [h₁,h₂,← sum_filter_add_sum_filter_not U (fun T => T.card = 1) F]
    rw [show (∑ T ∈ U with T.card = 1, F T) =
        (k+1:ℕ) * (ringExpect p (A*Y) * ringExpect p (Y^k)) from
      ring_pair_part p k Y h.centered]
    ring
  have hL : (1:ℝ) ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*n by omega)
  have hl := zero_le_one.trans hL
  have hB := (norm_nonneg A).trans h.anchor_bound
  rw [he,norm_mul,Complex.norm_natCast,ringMomentCost]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le ..) hl).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun T : Finset (Fin (k+1)) => ¬ T.card = 1) U)
    (fun T _ _ => mul_nonneg (mul_nonneg (ringCumulantCost_nonneg p hB _ _)
      (ringMomentCost_nonneg p hB _ _)) (pow_nonneg hl _)))
  refine sum_le_sum fun T ht => ?_
  have hc := ringCumulantCost_nonneg p hB R T.card
  have hm := ringMomentCost_nonneg p hB R (k+1-T.card)
  rcases T.eq_empty_or_nonempty with he|he
  · subst T
    dsimp only [F]
    rw [ordered_empty,h.centered,zero_mul,norm_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hc hm) (pow_nonneg hl _)
  have hT := card_pos.mpr he
  have ht' := (mem_filter.mp ht).2
  have hTk : T.card ≤ k+1 := by simpa using card_le_univ T
  have hg : (k+1-T.card)/2+1 ≤ (k+1)/2 := by omega
  dsimp only [F]
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (ring_ordered_sum p hn h T)
    (ring_moment_bound p hn h (k+1-T.card)) (norm_nonneg _) hc) hl).trans ?_
  refine (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hL hg) (mul_nonneg hc hm)))
  rw [pow_succ]
  ring

end Hubbard.Line
