module

public import Hubbard.RingWickBlock

/-!
# The ordered Wick term and the absolute sum of the remainder

The moment and its remainder are estimated together. A pair passes the
remainder to the complementary word. A larger block uses the full moment
of that word and has already saved the required volume power.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace Cumulant Finset Real

namespace RingWick
open RingMixed

/-- There are `k` coordinates in the ambient sum and `m` in the word.
For the empty remainder the summed quantity is zero. -/
def volumePower (k m : ℕ) (b : Bool) := k - (m + if b then 2 else 1) / 2

theorem volumePower_univ (k : ℕ) : volumePower k k true = (k-1)/2 := by
  simp only [volumePower,↓reduceIte]
  omega

theorem volumePower_step {k m r : ℕ} (hm : m < k) (hr : 0 < r) (hr' : r ≤ m)
    (b : Bool) :
    k - r + volumePower k (m-r) (keep b r) ≤ volumePower k (m+1) b + k := by
  cases b <;> by_cases h : r = 1 <;> simp [volumePower,keep,h] <;> omega

private theorem split_exp {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    c*(a+1)^2 + (c+1)*b^2 ≤ (c+1)*(a+b+1)^2 - (a+b) := by
  have hp := mul_nonneg (mul_nonneg hc (show 0 ≤ a+1 by positivity)) hb
  nlinarith [mul_nonneg ha hb]

variable {n k R : ℕ} [NeZero n] {B : ℝ} (p : Model) {A : Fin k → Chain.Space (2*n)}

theorem sum_rest (hB : 0 ≤ B)
    (hA : ∀ i, A i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R})
    (hb : ∀ i, ‖A i‖ ≤ B) (hz : ∀ i, ringExpect p (A i) = 0)
    (s : Finset (Fin k)) (b : Bool) :
    ∑ f, rest p A s b f ≤ exp ((spanGrowth p R B+1) * (s.card:ℝ)^2) *
      ((2*n:ℕ):ℝ)^(volumePower k s.card b) := by
  let c := spanGrowth p R B
  let L : ℝ := ((2*n:ℕ):ℝ)
  have hc : 0 ≤ c := (spanGrowth_pos p hB R).le
  have hL : 1 ≤ L := by
    unfold L
    have := NeZero.pos n
    exact_mod_cast (show 1 ≤ 2*n by omega)
  have hL' := zero_lt_one.trans_le hL
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|hs
    · subst s
      cases b
      · simp [rest,residual,volumePower,ringExpect_unit]
      · simp only [rest,residual,word_empty,ringExpect_unit,↓reduceIte,Wick_empty,
          sub_self,norm_zero,sum_const_zero]
        positivity
    let a := s.min' hs
    let U := s.erase a
    have ha : a ∈ s := min'_mem s hs
    have hU : U.card + 1 = s.card := card_erase_add_one ha
    have hUk : U.card < k := by
      have : s.card ≤ k := by simpa using card_le_univ s
      omega
    let z := (c+1)*(s.card:ℝ)^2 - U.card
    have hcenter (f : Fin k → Fin (2*n)) : ringExpect p (placed A f a) = 0 :=
      (ringShift_expect p _ _).trans (hz a)
    have hsplit (f : Fin k → Fin (2*n)) :
        rest p A s b f ≤ ∑ t ∈ U.powerset,
          block p A a t f * rest p A (U \ t) (keep b t.card) f := by
      have h := residual_step (X := placed A f) (ringExpect_unit p _) hs (hcenter f) b
      rw [rest,h]
      refine (norm_sum_le ..).trans_eq (sum_congr rfl fun t _ => ?_)
      rw [norm_mul]
      rfl
    have hterm (t : Finset (Fin k)) (ht : t ∈ U.powerset) :
        ∑ f, block p A a t f * rest p A (U \ t) (keep b t.card) f ≤
          exp z * L^(volumePower k s.card b) := by
      rcases t.eq_empty_or_nonempty with h₀|ht₀
      · subst t
        simp only [block,ordered_empty,hcenter,norm_zero,zero_mul,sum_const_zero]
        positivity
      have ht' : t ⊆ U := mem_powerset.mp ht
      have hta : a ∉ t := fun h => notMem_erase a s (ht' h)
      have hv : U \ t ⊂ s := Finset.ssubset_of_subset_of_ssubset sdiff_subset (erase_ssubset ha)
      have hd : Disjoint (insert a t) (U \ t) := by
        refine disjoint_left.mpr fun i hi hi' => ?_
        obtain ⟨hu,hn⟩ := mem_sdiff.mp hi'
        rcases mem_insert.mp hi with rfl|ht
        · exact notMem_erase _ _ hu
        · exact hn ht
      apply le_of_mul_le_mul_right _ (show 0 < ((2*n:ℕ):ℝ)^k by positivity)
      rw [factor_sum p A a t (U \ t) _ hd]
      refine (mul_le_mul (block_sum p hA hb a hta) (ih _ hv (keep b t.card))
        (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans ?_
      change exp (c * ((t.card:ℝ)+1)^2) * L^(k-t.card) *
        (exp ((c+1) * ((U \ t).card:ℝ)^2) * L^(volumePower k (U \ t).card (keep b t.card))) ≤
        exp z * L^(volumePower k s.card b) * L^k
      rw [mul_mul_mul_comm,← exp_add,← pow_add,mul_assoc,← pow_add]
      refine mul_le_mul (exp_le_exp.mpr ?_) (pow_le_pow_right₀ hL ?_) (by positivity)
        (exp_pos _).le
      · have heq : (t.card:ℝ) + ((U \ t).card:ℝ) = U.card := by
          exact_mod_cast (show t.card + (U \ t).card = U.card by
            rw [card_sdiff_of_subset ht',Nat.add_sub_of_le (card_le_card ht')])
        have h := split_exp (Nat.cast_nonneg (α := ℝ) t.card)
          (Nat.cast_nonneg (α := ℝ) (U \ t).card) hc
        rw [heq] at h
        unfold z
        rw [← hU,Nat.cast_add,Nat.cast_one]
        exact h
      · rw [card_sdiff_of_subset ht',← hU]
        exact volumePower_step hUk (card_pos.mpr ht₀) (card_le_card ht') b
    refine (sum_le_sum fun f _ => hsplit f).trans ?_
    rw [sum_comm]
    refine (sum_le_sum hterm).trans ?_
    rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_assoc]
    have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL'.le _)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ U.card)
      (exp_pos _).le).trans_eq ?_
    unfold z
    rw [← exp_nat_mul,mul_one,← exp_add,add_comm (U.card:ℝ),sub_add_cancel]

end RingWick

/-- Absolute error of the ordered Gaussian pairing approximation on the
physical even ring. Each label has its own centred, even local factor. -/
theorem ring_wick_remainder (p : Model) (R : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (hn : 1 ≤ n),
      letI : NeZero n := ⟨by omega⟩
      ∀ (k : ℕ) (A : Fin k → Chain.Space (2*n)),
        (∀ i, A i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R}) →
        (∀ i, ‖A i‖ ≤ B) → (∀ i, ringExpect p (A i) = 0) →
          let X := fun (f : Fin k → Fin (2*n)) (i : Fin k) => ringShift (f i) (A i)
          ∑ f : Fin k → Fin (2*n),
            ‖ringExpect p (List.ofFn (X f)).prod - Wick (ringExpect p) (X f) univ‖ ≤
            Real.exp (C * ((k:ℝ)+1)^2) * ((2*n:ℕ):ℝ)^((k-1)/2) := by
  have hb := zero_le_one.trans hB
  have hc := spanGrowth_pos p hb R
  refine ⟨spanGrowth p R B + 1,by positivity,?_⟩
  intro n hn
  let hn' : NeZero n := ⟨by omega⟩
  intro k A hA hnorm hz
  have h := RingWick.sum_rest p hb hA hnorm hz univ true
  rw [card_univ,Fintype.card_fin,RingWick.volumePower_univ] at h
  simp only [RingWick.rest,RingWick.residual,↓reduceIte,word,Fin.sort_univ] at h
  simp only [List.ofFn_eq_map]
  refine h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right zero_le_one) _) (by positivity)

end Hubbard.Line
