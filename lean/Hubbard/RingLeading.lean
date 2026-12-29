module

public import Hubbard.RingLeadingSum

/-!
# Leading reduction for mixed positive degrees on the even ring

In a subword estimate all ambient coordinates are summed. Only labels
in the selected set must satisfy the support, norm and degree conditions.
Thus a factor already removed in the first block may be arbitrary.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace Cumulant Finset Real RingMixed

section Subwords

variable {n k R : ℕ} [NeZero n] {B : ℝ} (p : Model)
  {A : Fin k → Chain.Space (2*n)}

theorem RingLeading.sum_subset (hB : 0 ≤ B) (d : Fin k → ℕ) (s : Finset (Fin k))
    (hA : ∀ i ∈ s, A i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R})
    (hb : ∀ i ∈ s, ‖A i‖ ≤ B) (hd : ∀ i ∈ s, 0 < d i)
    (hz : ∀ i ∈ s, d i = 1 → ringExpect p (A i) = 0) (b : Bool) :
    ∑ f, RingLeading.rest p A d s b f ≤
      exp ((spanGrowth p R B+1) * (s.card:ℝ)^2) *
        ((2*n:ℕ):ℝ)^(k-s.card + ((∑ i ∈ s, d i) - if b then 1 else 0)/2) := by
  let Y := fun i => if i ∈ s then A i else 0
  have he (i) (hi : i ∈ s) : Y i = A i := ite_eq_left hi
  have hy (i) : Y i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R} := by
    by_cases hi : i ∈ s
    · rw [he i hi]; exact hA i hi
    · rw [show Y i = 0 from ite_eq_right hi]; exact zero_mem _
  have hyb (i) : ‖Y i‖ ≤ B := by
    by_cases hi : i ∈ s
    · rw [he i hi]; exact hb i hi
    · rw [show Y i = 0 from ite_eq_right hi,norm_zero]; exact hB
  have hyz (i) (hi : i ∈ s) (hi' : d i = 1) : ringExpect p (Y i) = 0 := by
    rw [he i hi,hz i hi hi']
  have h := RingLeading.sum_rest p hB hy hyb d s hd hyz b
  have hL : (1:ℝ) ≤ ((2*n:ℕ):ℝ) := by
    have := NeZero.pos n
    exact_mod_cast (show 1 ≤ 2*n by omega)
  have hp : RingLeading.volumePower d s b ≤ k-s.card + ((∑ i ∈ s, d i) - if b then 1 else 0)/2 := by
    unfold RingLeading.volumePower
    omega
  refine le_trans (le_of_eq (sum_congr rfl fun f _ => ?_))
    (h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hp) (exp_pos _).le))
  have hv (i) (hi : i ∈ s) : placed A f i = placed Y f i := by rw [placed,placed,he i hi]
  rw [RingLeading.rest,RingLeading.rest,RingLeading.residual_congr _ _ _ hv]

/-- The full mixed moment on an arbitrary subset of the labels. -/
theorem ring_full_moment_subset (hB : 0 ≤ B) (d : Fin k → ℕ) (s : Finset (Fin k))
    (hA : ∀ i ∈ s, A i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R})
    (hb : ∀ i ∈ s, ‖A i‖ ≤ B) (hd : ∀ i ∈ s, 0 < d i)
    (hz : ∀ i ∈ s, d i = 1 → ringExpect p (A i) = 0) :
    ∑ f : Fin k → Fin (2*n), ‖ringExpect p (word (placed A f) s)‖ ≤
      exp ((spanGrowth p R B+1) * (s.card:ℝ)^2) *
        ((2*n:ℕ):ℝ)^(k-s.card + (∑ i ∈ s, d i)/2) := by
  simpa only [RingLeading.rest,RingLeading.residual,Bool.false_eq_true,ite_false,sub_zero,
    Nat.sub_zero] using RingLeading.sum_subset p hB d s hA hb hd hz false

/-- The absolute error on a subword after subtracting its degree-two blocks. -/
theorem ring_leading_remainder_subset (hB : 0 ≤ B) (d : Fin k → ℕ) (s : Finset (Fin k))
    (hA : ∀ i ∈ s, A i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R})
    (hb : ∀ i ∈ s, ‖A i‖ ≤ B) (hd : ∀ i ∈ s, 0 < d i)
    (hz : ∀ i ∈ s, d i = 1 → ringExpect p (A i) = 0) :
    ∑ f : Fin k → Fin (2*n), ‖ringExpect p (word (placed A f) s) -
        Leading (ringExpect p) (placed A f) d s‖ ≤
      exp ((spanGrowth p R B+1) * (s.card:ℝ)^2) *
        ((2*n:ℕ):ℝ)^(k-s.card + ((∑ i ∈ s, d i)-1)/2) := by
  simpa only [RingLeading.rest,RingLeading.residual,↓reduceIte] using
    RingLeading.sum_subset p hB d s hA hb hd hz true

end Subwords

/-- All positive degrees, with centring required only at degree one.
The constant is uniform in the assignment of degrees. -/
theorem ring_leading_remainder (p : Model) (R : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (hn : 1 ≤ n),
      letI : NeZero n := ⟨by omega⟩
      ∀ (k : ℕ) (A : Fin k → Chain.Space (2*n)),
        (∀ i, A i ∈ evenAlg annihilator {z | pos (addSite (2*n) z) ∈ box R}) →
        (∀ i, ‖A i‖ ≤ B) → ∀ d : Fin k → ℕ, (∀ i, 0 < d i) →
        (∀ i, d i = 1 → ringExpect p (A i) = 0) →
          ∑ f : Fin k → Fin (2*n), ‖ringExpect p (List.ofFn (placed A f)).prod -
            Leading (ringExpect p) (placed A f) d univ‖ ≤
            Real.exp (C * ((k:ℝ)+1)^2) * ((2*n:ℕ):ℝ)^(((∑ i, d i)-1)/2) := by
  have hb := zero_le_one.trans hB
  have hc := spanGrowth_pos p hb R
  refine ⟨spanGrowth p R B + 1,by positivity,?_⟩
  intro n hn
  let hn' : NeZero n := ⟨by omega⟩
  intro k A hA hnorm d hd hz
  have h := ring_leading_remainder_subset (A := A) p hb d univ
    (fun i _ => hA i) (fun i _ => hnorm i) (fun i _ => hd i) (fun i _ => hz i)
  rw [card_univ,Fintype.card_fin,Nat.sub_self,zero_add] at h
  simp only [word,Fin.sort_univ] at h
  simp only [List.ofFn_eq_map]
  refine h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (le_add_of_nonneg_right zero_le_one) _) (by positivity)

end Hubbard.Line
