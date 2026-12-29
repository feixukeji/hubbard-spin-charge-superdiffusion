module

public import Hubbard.RingMarkedWord

/-!
# Gibbs norm of a normalised word with one marked factor

A centred factor costs one unit of degree in the squared estimate and
an unrestricted factor costs two. The marked factor supplies three
additional units, giving the power −3/2 after taking the square root.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Finset

namespace RingMarked
variable {k : ℕ}

def free (d : Fin k → ℕ) (j i : Fin k) : Bool :=
  decide (¬(d i = 1 ∨ i = j ∧ d i = 4))

theorem degree_budget (d : Fin k → ℕ) (hd : ∀ i, 0 < d i) (j : Fin k) (hj : 4 ≤ d j) :
    k + (univ.filter (fun i => free d j i)).card + 3 ≤ ∑ i, d i := by
  have h (i : Fin k) (_ : i ∈ univ) :
      1 + (if free d j i then 1 else 0) + (if i = j then 3 else 0) ≤ d i := by
    have := hd i
    by_cases he : i = j
    · subst i
      by_cases h4 : d j = 4
      · simp [free,h4]
      rw [ite_eq_left (rfl : j = j)]
      split <;> omega
    · simp only [free,decide_eq_true_eq,he,false_and,or_false,ite_false]
      split <;> omega
  have ht := sum_le_sum h
  rw [sum_add_distrib,sum_add_distrib,← card_filter] at ht
  simpa using ht

theorem pair_degree (u : Fin k → Bool) :
    (univ.filter fun i => !pair u u i).card / 2 +
      (univ.filter fun i => pair u u i).card = k + (univ.filter fun i => u i).card := by
  have h := card_filter_add_card_filter_not (s := univ) (fun i => pair u u i = true)
  have ht : (univ.filter fun i => pair u u i).card =
      (univ.filter fun i => u i).card + (univ.filter fun i => u i).card := by
    rw [card_filter,Fin.sum_univ_add]
    simp only [pair,Fin.append_left,Fin.append_right,card_filter]
    exact congrArg (· + ∑ i, if u i then 1 else 0)
      (Equiv.sum_comp Fin.revPerm (fun i => if u i then 1 else 0))
  simp at h ⊢
  omega

theorem normalization {x c : ℝ} {m D : ℕ} (hx : 1 ≤ x) (hc : 0 < c)
    (hd : m + 3 ≤ D) (k : ℕ) :
    (((Real.sqrt x)⁻¹)^D)^2 * (Real.exp (c * (((k+k:ℕ):ℝ)+1)^2) * x^m) ≤
      (Real.exp ((2*c) * ((k:ℝ)+1)^2) * x^(-3/2:ℝ))^2 := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hscale : (((Real.sqrt x)⁻¹)^D)^2 = (x^D)⁻¹ := by
    rw [← pow_mul,Nat.mul_comm D 2,pow_mul,inv_pow,Real.sq_sqrt hx'.le,inv_pow]
  have hvol : (x^D)⁻¹ * x^m ≤ (x^(-3/2:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast hx'.le,← Real.rpow_natCast x D,
      ← Real.rpow_neg hx'.le,← Real.rpow_natCast x m,← Real.rpow_add hx']
    apply Real.rpow_le_rpow_of_exponent_le hx
    have hd' : (m:ℝ) + 3 ≤ D := by exact_mod_cast hd
    push_cast
    linarith
  rw [hscale,mul_left_comm,mul_pow]
  refine mul_le_mul ?_ hvol (by positivity) (by positivity)
  rw [sq (Real.exp _),← Real.exp_add,Real.exp_le_exp,Nat.cast_add]
  nlinarith [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) k)]

end RingMarked

open RingMarked in
/-- A single mark of degree at least four gives a volume gain of `L^(-3/2)`
for arbitrary coefficients of modulus at most one. -/
theorem ring_marked_word_bound (p : Model) (R : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ (n : ℕ) (hn : 1 ≤ n),
      letI : NeZero n := ⟨by omega⟩
      ∀ (k : ℕ) (A : Fin k → Chain.Space (2*n)),
        (∀ i, A i ∈ evenSupp n (box R : Set ℤ)) → (∀ i, ‖A i‖ ≤ B) →
        ∀ (d : Fin k → ℕ), (∀ i, 0 < d i) → ∀ j : Fin k, 4 ≤ d j →
        (∀ i, (d i = 1 ∨ i = j ∧ d i = 4) → ringExpect p (A i) = 0) →
        ∀ w : (Fin k → Fin (2*n)) → ℂ, (∀ f, ‖w f‖ ≤ 1) →
          let W := ∑ f : Fin k → Fin (2*n),
            w f • (List.ofFn fun i => ringShift (f i) (A i)).prod
          ringNorm p (((((Real.sqrt ((2*n:ℕ):ℝ))⁻¹ : ℝ) : ℂ)^(∑ i, d i)) • W) ≤
            Real.exp (C * ((k:ℝ)+1)^2) * ((2*n:ℕ):ℝ)^(-3/2:ℝ) := by
  obtain ⟨c,hc,hm⟩ := ring_mixed_moment_sum p R B hB
  refine ⟨2*c,by positivity,?_⟩
  intro n hn
  let hn' : NeZero n := ⟨by omega⟩
  intro k A hA hb d hd j hj hz w hw
  let u := free d j
  have hzero (i) (hi : u i = false) : ringExpect p (A i) = 0 :=
    hz i (by simpa only [u,free,decide_eq_false_iff_not,not_not] using hi)
  have ha (i) : doubled A i ∈ evenSupp n (box R : Set ℤ) := by
    induction i using Fin.addCases with
    | left i => rw [doubled,pair,Fin.append_left]; exact star_mem (hA i.rev)
    | right i => rw [doubled,pair,Fin.append_right]; exact hA i
  have ha' (i) : ‖doubled A i‖ ≤ B := by
    induction i using Fin.addCases with
    | left i => rw [doubled,pair,Fin.append_left,norm_star]; exact hb i.rev
    | right i => rw [doubled,pair,Fin.append_right]; exact hb i
  have hz' (i) (hi : pair u u i = false) : ringExpect p (doubled A i) = 0 := by
    induction i using Fin.addCases with
    | left i =>
      rw [pair,Fin.append_left] at hi
      rw [doubled,pair,Fin.append_left,expect_star,hzero _ hi,star_zero]
    | right i =>
      rw [pair,Fin.append_right] at hi
      rw [doubled,pair,Fin.append_right,hzero _ hi]
  have h := hm n hn (k+k) (doubled A) ha ha' (pair u u) hz'
  rw [pair_degree] at h
  let x : ℝ := ((2*n:ℕ):ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ 2*n by omega)
  let z := ((Real.sqrt x)⁻¹ : ℝ)
  change Real.sqrt (ringExpect p (star (((z:ℂ)^(∑ i, d i)) • weighted A w) *
    (((z:ℂ)^(∑ i, d i)) • weighted A w))).re ≤ _
  refine Real.sqrt_le_iff.mpr ⟨by positivity,(Complex.re_le_norm _).trans ?_⟩
  rw [norm_expect_square_smul,norm_pow,Complex.norm_of_nonneg (show 0 ≤ z by unfold z; positivity)]
  exact (mul_le_mul_of_nonneg_left ((weighted_square_le p A w hw).trans h)
    (sq_nonneg _)).trans (normalization hx hc (degree_budget d hd j hj) k)

end Hubbard.Line
