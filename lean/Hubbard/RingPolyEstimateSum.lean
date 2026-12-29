module

public import Hubbard.RingMomentError

/-!
# Static values of an ordered polynomial and their finite-sum errors

The two orientations keep track of the adjoint in the Hermitian test.
All comparison lemmas in this file work with arbitrary complex word
values, independently of any realization of those words.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open Finset Real

def orient (b : Bool) (s : List ℕ) := if b then s.reverse else s

theorem orient_sum (b : Bool) (s : List ℕ) : (orient b s).sum = s.sum := by
  cases b <;> simp [orient]

theorem orient_pos (b : Bool) {s : List ℕ} (hs : ∀ k ∈ s, 0 < k) :
    ∀ k ∈ orient b s, 0 < k := by
  cases b <;> simpa [orient] using hs

variable {ι : Type*}

def pointValue (F : Bool → List ℕ → ℕ → ℂ) (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ) :=
  (2 : ℂ)⁻¹ * ∑ b : Bool, ∑ i ∈ s, (z i : ℂ) * F true (orient b (q i)) 1

def squareValue (F : Bool → List ℕ → ℕ → ℂ) (s : Finset ι) (z : ι → ℝ) (q : ι → List ℕ) :=
  (4 : ℂ)⁻¹ * ∑ b : Bool, ∑ b' : Bool, ∑ i ∈ s, ∑ j ∈ s,
    (z i : ℂ) * (z j : ℂ) * F false (orient b (q i) ++ orient b' (q j)) 2

variable {E : ℝ} {F G : Bool → List ℕ → ℕ → ℂ}
  {s : Finset ι} {z : ι → ℝ} {q : ι → List ℕ}

/-- The linear value costs one copy of the coefficient mass. -/
theorem pointValue_error
    (h : ∀ b, ∀ i ∈ s, ‖F true (orient b (q i)) 1 - G true (orient b (q i)) 1‖ ≤ E) :
    ‖pointValue F s z q - pointValue G s z q‖ ≤ (∑ i ∈ s, |z i|) * E := by
  have he (b : Bool) :
      ‖(∑ i ∈ s, (z i : ℂ) * F true (orient b (q i)) 1) -
        ∑ i ∈ s, (z i : ℂ) * G true (orient b (q i)) 1‖ ≤ (∑ i ∈ s, |z i|) * E := by
    rw [← sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h b i hi) (abs_nonneg _)
  rw [pointValue, pointValue, ← mul_sub, norm_mul, ← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun b _ => he b))
    (norm_nonneg _)).trans_eq ?_
  rw [Fintype.sum_bool, norm_inv, Complex.norm_ofNat]
  ring

/-- Both orientation averages have total mass one. The remaining cost
for a square is the square of the coefficient mass. -/
theorem squareValue_error
    (h : ∀ b b', ∀ i ∈ s, ∀ j ∈ s,
      ‖F false (orient b (q i) ++ orient b' (q j)) 2 -
       G false (orient b (q i) ++ orient b' (q j)) 2‖ ≤ E) :
    ‖squareValue F s z q - squareValue G s z q‖ ≤ (∑ i ∈ s, |z i|)^2 * E := by
  let H := fun (T : Bool → List ℕ → ℕ → ℂ) (b b' : Bool) =>
    ∑ i ∈ s, ∑ j ∈ s, (z i : ℂ) * (z j : ℂ) *
      T false (orient b (q i) ++ orient b' (q j)) 2
  have he (b b' : Bool) : ‖H F b b' - H G b b'‖ ≤ (∑ i ∈ s, |z i|)^2 * E := by
    unfold H
    rw [← sum_sub_distrib, sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine (norm_sum_le ..).trans (sum_le_sum fun i hi => ?_)
    rw [← sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le ..).trans (sum_le_sum fun j hj => ?_)
    rw [← mul_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h b b' i hi j hj) (by positivity)
  change ‖(4 : ℂ)⁻¹ * (∑ b, ∑ b', H F b b') - (4 : ℂ)⁻¹ * (∑ b, ∑ b', H G b b')‖ ≤ _
  rw [← mul_sub, norm_mul, ← sum_sub_distrib]
  have hb (b : Bool) :
      ‖(∑ b', H F b b') - ∑ b', H G b b'‖ ≤ ∑ _b' : Bool, (∑ i ∈ s, |z i|)^2 * E := by
    rw [← sum_sub_distrib]
    exact (norm_sum_le ..).trans (sum_le_sum fun b' _ => he b b')
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le ..).trans (sum_le_sum fun b _ => hb b))
    (norm_nonneg _)).trans_eq ?_
  simp only [Fintype.sum_bool, norm_inv, Complex.norm_ofNat]
  ring

/-- Transfer a word-by-word estimate to both static values without any
increase of the error. The hypothesis includes the coefficient budget
for two factors; the spin powers are one and two respectively. -/
theorem values_error {N : ℕ} (ha : admissible N s z q) (hE : 0 ≤ E)
    (h : ∀ (b : Bool) (w : List ℕ) (u : ℕ),
      (∀ k ∈ w, 0 < k) → 0 < u + w.sum → u + w.sum ≤ 2*N+2 →
      exp (2*(N : ℝ)^2) * ‖F b w u - G b w u‖ ≤ E) :
    ‖pointValue F s z q - pointValue G s z q‖ ≤ E ∧
    ‖squareValue F s z q - squareValue G s z q‖ ≤ E := by
  let M := exp (2*(N : ℝ)^2)
  have hm : 0 < M := exp_pos _
  have he (b : Bool) (w : List ℕ) (u : ℕ) (hw : ∀ k ∈ w, 0 < k)
      (hu : 0 < u + w.sum) (hd : u + w.sum ≤ 2*N+2) :
      ‖F b w u - G b w u‖ ≤ E / M :=
    (le_div_iff₀ hm).mpr (by rw [mul_comm]; exact h b w u hw hu hd)
  have hb {a : ℝ} (h₁ : a ≤ M) : a * (E/M) ≤ E :=
    (mul_le_mul_of_nonneg_right h₁ (div_nonneg hE hm.le)).trans_eq (mul_div_cancel₀ _ hm.ne')
  have h₁ : (∑ i ∈ s, |z i|) ≤ M :=
    ha.2.trans (exp_le_exp.mpr (by nlinarith [sq_nonneg (N : ℝ)]))
  have h₂ : (∑ i ∈ s, |z i|)^2 ≤ M := by
    refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) ha.2 2).trans_eq ?_
    rw [sq, ← exp_add, ← two_mul]
  constructor
  · refine (pointValue_error (E := E/M) ?_).trans (hb h₁)
    intro b i hi
    obtain ⟨hi₀, _, hi₁⟩ := ha.1 i hi
    exact he true _ 1 (orient_pos b hi₀) (by omega) (by rw [orient_sum]; omega)
  · refine (squareValue_error (E := E/M) ?_).trans (hb h₂)
    intro b b' i hi j hj
    obtain ⟨hi₀, _, hi₁⟩ := ha.1 i hi
    obtain ⟨hj₀, _, hj₁⟩ := ha.1 j hj
    refine he false _ 2 ?_ (by omega) ?_
    · intro k hk
      exact (List.mem_append.mp hk).elim (orient_pos b hi₀ k) (orient_pos b' hj₀ k)
    · rw [List.sum_append, orient_sum, orient_sum]
      omega

end Hubbard.RingSeries
