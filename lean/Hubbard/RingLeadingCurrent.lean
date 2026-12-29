module

public import Hubbard.RingLeadingCurrentBlock

/-!
# Leading reduction after summing the current position

The expectation and the degree-one overlaps vanish for the total
current. The current block therefore has degree at least two in the
other labels. At degree two it is paired with the complementary
remainder; at higher degree the full complementary moment suffices.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace Cumulant Finset Real RingMixed

namespace RingLeadingCurrent
open RingLeading (volumePower keep rest)

variable {k n R : ℕ} [NeZero n] {B : ℝ} (p : Model)
  {A : Fin k → Chain.Space (2*n)} {J : Chain.Space (2*n)}

theorem volume_step (d : Fin k → ℕ) (t : Finset (Fin k)) (hm : 2 ≤ ∑ i ∈ t, d i) (cut : Bool) :
    k+1-t.card + volumePower d (univ \ t) (keep cut (∑ i ∈ t, d i)) ≤
      ((∑ i, d i)-if cut then 1 else 0)/2 + k := by
  have hle : t.card ≤ k := by simpa using card_le_univ t
  have hpos : 0 < t.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (by
    rintro rfl
    simp at hm))
  have hsum := sum_sdiff (f := d) (subset_univ t)
  rw [volumePower,card_sdiff_of_subset (subset_univ t),card_univ,Fintype.card_fin,keep]
  cases cut <;> by_cases h : (∑ i ∈ t, d i) = 2 <;> simp only [h,↓reduceIte,Bool.false_eq_true] <;> omega

private theorem split_exp {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    c*(a+1)^2 + (c+1)*b^2 ≤ (c+1)*(a+b+1)^2 - (a+b) := by
  have hp := mul_nonneg (mul_nonneg hc (show 0 ≤ a+1 by positivity)) hb
  nlinarith [mul_nonneg ha hb]

theorem sum_estimate
    (hJ : J ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R}) (hJB : ‖J‖ ≤ B)
    (hA : ∀ i, A i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R})
    (hb : ∀ i, ‖A i‖ ≤ B) (d : Fin k → ℕ) (hd : ∀ i, 0 < d i)
    (hz : ∀ i, d i = 1 → ringExpect p (A i) = 0)
    (h₀ : ringExpect p (total J) = 0)
    (h₁ : ∀ i, d i = 1 → ringExpect p (total J * A i) = 0) (cut : Bool) :
    ∑ f : Fin k → Fin (2*n), ‖ringExpect p (total J * word (placed A f) univ) -
         (if cut then LeadingCurrent (ringExpect p) (total J) (placed A f) d else 0)‖ ≤
      exp ((spanGrowth p R B+1) * ((k:ℝ)+1)^2) *
        ((2*n:ℕ):ℝ)^(((∑ i, d i)-if cut then 1 else 0)/2) := by
  let c := spanGrowth p R B
  let L : ℝ := ((2*n:ℕ):ℝ)
  let z := (c+1)*((k:ℝ)+1)^2 - k
  have hB := (norm_nonneg J).trans hJB
  have hc : 0 ≤ c := (spanGrowth_pos p hB R).le
  have hL : 1 ≤ L := by
    unfold L
    have := NeZero.pos n
    exact_mod_cast (show 1 ≤ 2*n by omega)
  have hL' := zero_lt_one.trans_le hL
  have hover (f : Fin k → Fin (2*n)) (i) (hi : d i = 1) :
      ringExpect p (total J * placed A f i) = 0 :=
    (total_placed p J A f i).trans (h₁ i hi)
  have hsplit (f : Fin k → Fin (2*n)) :
      ‖ringExpect p (total J * word (placed A f) univ) -
         (if cut then LeadingCurrent (ringExpect p) (total J) (placed A f) d else 0)‖ ≤
      ∑ t ∈ (univ : Finset (Fin k)).powerset,
         block p J A t f * rest p A d (univ \ t) (keep cut (∑ i ∈ t, d i)) f := by
    have he : ringExpect p (total J * word (placed A f) univ) -
        (if cut then LeadingCurrent (ringExpect p) (total J) (placed A f) d else 0) =
        ∑ t ∈ (univ : Finset (Fin k)).powerset, ordered (ringExpect p) (total J) (placed A f) t *
          RingLeading.residual (ringExpect p) (placed A f) d (univ \ t)
            (keep cut (∑ i ∈ t, d i)) := by
      cases cut
      · simp only [Bool.false_eq_true,ite_false,sub_zero,keep,ite_self,RingLeading.residual]
        exact (reconstruct (m := fun t => ringExpect p (word (placed A f) t))
          (by rw [word_empty,ringExpect_unit])
          (fun t => ringExpect p (total J * word (placed A f) t)) univ).symm
      · exact current_step (ringExpect_unit p _) hd h₀ (hover f)
    rw [he]
    refine (norm_sum_le ..).trans_eq (sum_congr rfl fun t _ => ?_)
    rw [norm_mul]
    rfl
  have hterm (t : Finset (Fin k)) (_ : t ∈ (univ : Finset (Fin k)).powerset) :
       ∑ f, block p J A t f * rest p A d (univ \ t) (keep cut (∑ i ∈ t, d i)) f ≤
         exp z * L^(((∑ i, d i)-if cut then 1 else 0)/2) := by
    rcases lt_or_ge (∑ i ∈ t, d i) 2 with hm|hm
    · have he (f : Fin k → Fin (2*n)) : block p J A t f = 0 := by
        rw [block,ordered_small hd h₀ (hover f) hm,norm_zero]
      simp only [he,zero_mul,sum_const_zero]
      positivity
    let v := (univ : Finset (Fin k)) \ t
    let b := keep cut (∑ i ∈ t, d i)
    have hr := RingLeading.sum_rest p hB hA hb d v (fun i _ => hd i) (fun i _ => hz i) b
    apply le_of_mul_le_mul_right _ (show 0 < ((2*n:ℕ):ℝ)^k by positivity)
    rw [factor_sum]
    refine (mul_le_mul (block_sum p hJ hJB hA hb t) hr
      (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)).trans ?_
    change exp (c * ((t.card:ℝ)+1)^2) * L^(k+1-t.card) *
      (exp ((c+1)*(v.card:ℝ)^2) * L^(volumePower d v b)) ≤
       exp z * L^(((∑ i, d i)-if cut then 1 else 0)/2) * L^k
    rw [mul_mul_mul_comm,← exp_add,← pow_add,mul_assoc,← pow_add]
    refine mul_le_mul (exp_le_exp.mpr ?_) (pow_le_pow_right₀ hL (volume_step d t hm cut))
      (by positivity) (exp_pos _).le
    have hsize : t.card + v.card = k := by
      unfold v
      rw [card_sdiff_of_subset (subset_univ t),Nat.add_sub_of_le (card_le_card (subset_univ t)),
        card_univ,Fintype.card_fin]
    have heq : (t.card:ℝ) + (v.card:ℝ) = k := by exact_mod_cast hsize
    have h := split_exp (Nat.cast_nonneg (α := ℝ) t.card) (Nat.cast_nonneg (α := ℝ) v.card) hc
    rw [heq] at h
    exact h
  refine (sum_le_sum fun f _ => hsplit f).trans ?_
  rw [sum_comm]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,card_univ,Fintype.card_fin,Nat.cast_pow,
    Nat.cast_ofNat,← mul_assoc]
  have h₂ : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL'.le _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ k)
    (exp_pos _).le).trans_eq ?_
  unfold z
  rw [← exp_nat_mul,mul_one,← exp_add,add_comm (k:ℝ),sub_add_cancel]

end RingLeadingCurrent

/-- The total current is formed before taking the norm. Only this summed
current is required to have zero mean and zero degree-one overlaps. -/
theorem ring_leading_current_remainder (p : Model) (R : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (hn : 1 ≤ n),
      letI : NeZero n := ⟨by omega⟩
      ∀ (k : ℕ) (A : Fin k → Chain.Space (2*n)),
        (∀ i, A i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R}) →
        (∀ i, ‖A i‖ ≤ B) → ∀ d : Fin k → ℕ, (∀ i, 0 < d i) →
        (∀ i, d i = 1 → ringExpect p (A i) = 0) →
        ∀ J : Chain.Space (2*n),
        J ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R} → ‖J‖ ≤ B →
        let Jₜ := ∑ x : Fin (2*n), ringShift x J
        ringExpect p Jₜ = 0 → (∀ i, d i = 1 → ringExpect p (Jₜ * A i) = 0) →
        ∑ f : Fin k → Fin (2*n), ‖ringExpect p (Jₜ * (List.ofFn (placed A f)).prod) -
          LeadingCurrent (ringExpect p) Jₜ (placed A f) d‖ ≤
          Real.exp (C * ((k:ℝ)+1)^2) * ((2*n:ℕ):ℝ)^(((∑ i, d i)-1)/2) := by
  have hc := spanGrowth_pos p (zero_le_one.trans hB) R
  refine ⟨spanGrowth p R B + 1,by positivity,?_⟩
  intro n hn
  let hn' : NeZero n := ⟨by omega⟩
  intro k A hA hb d hd hz J hJ hJB Jₜ h₀ h₁
  have h := RingLeadingCurrent.sum_estimate p hJ hJB hA hb d hd hz h₀ h₁ true
  simp only [word,Fin.sort_univ] at h
  simp only [List.ofFn_eq_map]
  exact h

end Hubbard.Line
