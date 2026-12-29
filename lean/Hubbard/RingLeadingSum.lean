module

public import Hubbard.RingLeadingOrder
public import Hubbard.RingWickBlock

/-!
# Summing the degree-weighted reconstruction

All `k` positions are summed, including the free positions outside the
current subword. A singleton of degree one vanishes. Every other block
uses at least two units of degree for its one free anchor.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line.RingLeading
open Fock CARTrace Cumulant Finset Real RingMixed
open RingWick (block block_sum)

variable {k : ℕ}

/-- Subtract the remainder's one unit before dividing by two, counting
the free coordinates twice. This also works for the zero empty remainder. -/
def volumePower (d : Fin k → ℕ) (s : Finset (Fin k)) (b : Bool) :=
  (2 * (k - s.card) + (∑ i ∈ s, d i) - if b then 1 else 0) / 2

theorem volume_step {d : Fin k → ℕ} {s t : Finset (Fin k)} {a : Fin k}
    (ha : a ∈ s) (ht : t ⊆ s.erase a) (hm : 2 ≤ blockDegree d a t) (b : Bool) :
    k - t.card + volumePower d (s.erase a \ t) (keep b (blockDegree d a t)) ≤
      volumePower d s b + k := by
  have hsize : s.card ≤ k := by simpa using card_le_univ s
  have hcard := card_erase_add_one ha
  have hle := card_le_card ht
  have hsum : (∑ i ∈ s.erase a \ t, d i) + blockDegree d a t = ∑ i ∈ s, d i := by
    rw [blockDegree,add_comm (d a),← add_assoc,sum_sdiff ht,sum_erase_add _ _ ha]
  unfold volumePower
  rw [card_sdiff_of_subset ht]
  cases b <;> by_cases h : blockDegree d a t = 2 <;> simp [keep,h] <;> omega

private theorem split_exp {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    c*(a+1)^2 + (c+1)*b^2 ≤ (c+1)*(a+b+1)^2 - (a+b) := by
  have hp := mul_nonneg (mul_nonneg hc (show 0 ≤ a+1 by positivity)) hb
  nlinarith [mul_nonneg ha hb]

variable {n R : ℕ} [NeZero n] {B : ℝ} (p : Model) {A : Fin k → Chain.Space (2*n)}

def rest (A : Fin k → Chain.Space (2*n)) (d : Fin k → ℕ) (s : Finset (Fin k))
    (b : Bool) (f : Fin k → Fin (2*n)) :=
  ‖residual (ringExpect p) (placed A f) d s b‖

theorem factor_sum (A : Fin k → Chain.Space (2*n)) (d : Fin k → ℕ)
    (a : Fin k) (t v : Finset (Fin k)) (b : Bool) (hd : Disjoint (insert a t) v) :
    (∑ f, block p A a t f * rest p A d v b f) * ((2*n:ℕ):ℝ)^k =
      (∑ f, block p A a t f) * ∑ f, rest p A d v b f := by
  apply independent_sum _ _ hd
  · intro f g h
    have ha : placed A f a = placed A g a := by rw [placed,placed,h a (mem_insert_self ..)]
    have ht (i) (hi : i ∈ t) : placed A f i = placed A g i := by
      rw [placed,placed,h i (mem_insert_of_mem hi)]
    rw [block,block,ha,ordered_congr _ _ ht]
  · intro f g h
    have hv (i) (hi : i ∈ v) : placed A f i = placed A g i := by rw [placed,placed,h i hi]
    rw [rest,rest,residual_congr _ _ _ hv]

theorem sum_rest (hB : 0 ≤ B)
    (hA : ∀ i, A i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R})
    (hb : ∀ i, ‖A i‖ ≤ B) (d : Fin k → ℕ) (s : Finset (Fin k))
    (hd : ∀ i ∈ s, 0 < d i) (hz : ∀ i ∈ s, d i = 1 → ringExpect p (A i) = 0)
    (b : Bool) :
    ∑ f, rest p A d s b f ≤ exp ((spanGrowth p R B+1) * (s.card:ℝ)^2) *
      ((2*n:ℕ):ℝ)^(volumePower d s b) := by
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
      · simp only [rest,residual,word_empty,ringExpect_unit,↓reduceIte,Leading_empty,
          sub_self,norm_zero,sum_const_zero]
        positivity
    let a := s.min' hs
    let U := s.erase a
    have ha : a ∈ s := min'_mem s hs
    have hU : U.card + 1 = s.card := card_erase_add_one ha
    let z := (c+1)*(s.card:ℝ)^2 - U.card
    have hcenter (f : Fin k → Fin (2*n)) (h : d a = 1) : ringExpect p (placed A f a) = 0 :=
      (ringShift_expect p _ _).trans (hz a ha h)
    have hsplit (f : Fin k → Fin (2*n)) :
        rest p A d s b f ≤ ∑ t ∈ U.powerset,
          block p A a t f * rest p A d (U \ t) (keep b (blockDegree d a t)) f := by
      have h := residual_step (X := placed A f) (ringExpect_unit p _) hs hd (hcenter f) b
      rw [rest,h]
      refine (norm_sum_le ..).trans_eq (sum_congr rfl fun t _ => ?_)
      rw [norm_mul]
      rfl
    have hterm (t : Finset (Fin k)) (ht : t ∈ U.powerset) :
        ∑ f, block p A a t f * rest p A d (U \ t) (keep b (blockDegree d a t)) f ≤
          exp z * L^(volumePower d s b) := by
      have ht' : t ⊆ U := mem_powerset.mp ht
      by_cases hm : 2 ≤ blockDegree d a t
      swap
      · have hle := card_le_sum (s := t) (d := d) fun i hi => hd i (mem_erase.mp (ht' hi)).2
        have hda := hd a ha
        unfold blockDegree at hm
        have h₁ : d a = 1 := by omega
        have ht₀ := card_eq_zero.mp (show t.card = 0 by omega)
        subst t
        simp only [block,ordered_empty,fun f => hcenter f h₁,norm_zero,zero_mul,sum_const_zero]
        positivity
      have hta : a ∉ t := fun h => notMem_erase a s (ht' h)
      have hv : U \ t ⊂ s := Finset.ssubset_of_subset_of_ssubset sdiff_subset (erase_ssubset ha)
      have hdis : Disjoint (insert a t) (U \ t) := by
        refine disjoint_left.mpr fun i hi hi' => ?_
        obtain ⟨hu,hn⟩ := mem_sdiff.mp hi'
        rcases mem_insert.mp hi with rfl|ht
        · exact notMem_erase _ _ hu
        · exact hn ht
      let b' := keep b (blockDegree d a t)
      have hrest := ih _ hv (fun i hi => hd i (hv.1 hi)) (fun i hi => hz i (hv.1 hi)) b'
      apply le_of_mul_le_mul_right _ (show 0 < ((2*n:ℕ):ℝ)^k by positivity)
      rw [factor_sum p A d a t (U \ t) _ hdis]
      refine (mul_le_mul (block_sum p hA hb a hta) hrest
        (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans ?_
      change exp (c * ((t.card:ℝ)+1)^2) * L^(k-t.card) *
        (exp ((c+1) * ((U \ t).card:ℝ)^2) * L^(volumePower d (U \ t) b')) ≤
        exp z * L^(volumePower d s b) * L^k
      rw [mul_mul_mul_comm,← exp_add,← pow_add,mul_assoc,← pow_add]
      refine mul_le_mul (exp_le_exp.mpr ?_) (pow_le_pow_right₀ hL (volume_step ha ht' hm b))
        (by positivity) (exp_pos _).le
      have heq : (t.card:ℝ) + ((U \ t).card:ℝ) = U.card := by
        exact_mod_cast (show t.card + (U \ t).card = U.card by
          rw [card_sdiff_of_subset ht',Nat.add_sub_of_le (card_le_card ht')])
      have h := split_exp (Nat.cast_nonneg (α := ℝ) t.card)
        (Nat.cast_nonneg (α := ℝ) (U \ t).card) hc
      rw [heq] at h
      unfold z
      rw [← hU,Nat.cast_add,Nat.cast_one]
      exact h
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

end Hubbard.Line.RingLeading
