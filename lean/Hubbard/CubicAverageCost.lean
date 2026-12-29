module

public import Hubbard.CubicAverage
public import Hubbard.CubicContraction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FinCases

/-!
# Orthogonality and shifted lattice estimates for the averaged kernels

Disjoint diameter intervals give an exact sum of squares in the leading
channel. In the other channel the finite Cauchy inequality still retains
the small factor from the width. Both estimates allow missing scales.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

theorem sq_sum_disjoint {s : Finset ℕ} {f : ℕ → ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, i < j → f i ≠ 0 → f j ≠ 0 → False) :
    (∑ i ∈ s, f i)^2 = ∑ i ∈ s, (f i)^2 := by
  rw [sq,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases h₀ : f i = 0
  · rw [h₀,zero_mul,sq,zero_mul]
  rw [sq]
  congr 1
  refine Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_
  by_contra hn
  rcases hji.lt_or_gt with hlt|hgt
  · exact h j hj i hi hlt hn h₀
  · exact h i hi j hj hgt h₀ hn

theorem sum_sq_average {α : Type*} {K : ℕ} {B L : ℝ} {lead : Bool}
    (hK : 0 < K) {s : Finset α} {t : Finset ℕ} (ht : t.card ≤ K)
    (f : ℕ → α → ℝ)
    (hs : ∀ i ∈ t, ∑ x ∈ s, (f i x)^2 ≤ (B * (if lead then 1 else L))^2)
    (h : lead = true → ∀ x ∈ s, ∀ i ∈ t, ∀ j ∈ t, i < j →
      f i x ≠ 0 → f j x ≠ 0 → False) :
    (∑ x ∈ s, ((K:ℝ)⁻¹ * ∑ i ∈ t, f i x)^2) ≤
      (B * (if lead then (Real.sqrt K)⁻¹ else L))^2 := by
  have hc : (t.card:ℝ) ≤ K := by exact_mod_cast ht
  have he : (∑ x ∈ s, ∑ i ∈ t, (f i x)^2) ≤ (K:ℝ) * (B * (if lead then 1 else L))^2 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum hs).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  simp_rw [mul_pow,← Finset.mul_sum]
  cases lead with
  | false =>
    have h₁ (x : α) : (∑ i ∈ t, f i x)^2 ≤ (K:ℝ) * ∑ i ∈ t, (f i x)^2 :=
      (sq_sum_le_card_mul_sum_sq (s := t) (f := fun i => f i x)).trans
        (mul_le_mul_of_nonneg_right hc (by positivity))
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h₁ x))
      (sq_nonneg _)).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hk.le)
      (sq_nonneg _)).trans_eq ?_
    simp only [Bool.false_eq_true,↓reduceIte]
    field_simp
  | true =>
    have h₁ := Finset.sum_congr (s₁ := s) rfl (fun x hx => sq_sum_disjoint (h rfl x hx))
    refine (mul_le_mul_of_nonneg_left (h₁.trans_le he) (sq_nonneg _)).trans_eq ?_
    simp only [↓reduceIte,mul_one,inv_pow,Real.sq_sqrt hk.le]
    field_simp

theorem card_shifted_triple {ℓ a : ℝ} (hℓ : 1 ≤ ℓ) (ha : 1 ≤ a)
    {s : Finset (Fin 3 → ℤ)} (hs : ∀ x ∈ s, x 0 = 0) (ξ : Triple)
    (hh : ∀ x ∈ s, diameter (x 0 + ξ 0) (x 1 + ξ 1) (x 2 + ξ 2) ≤ 2*ℓ ∧
      minGap (x 0 + ξ 0) (x 1 + ξ 1) (x 2 + ξ 2) ≤ 4*a) :
    (s.card:ℝ) ≤ 135*a*ℓ := by
  have h := card_closeOffsets hℓ ha (ξ 1-ξ 0) (ξ 2-ξ 0)
  refine le_trans (Nat.cast_le.mpr ?_) h
  refine Finset.card_le_card_of_injOn (fun x => (x 1,x 2)) ?_ ?_
  · intro x hx
    have hi := hh x hx
    rw [hs x hx,Int.cast_zero,zero_add] at hi
    exact mem_closeOffsets hi.1 hi.2
  · intro x hx y hy hxy
    have h₁ : x 1 = y 1 := congrArg Prod.fst hxy
    have h₂ : x 2 = y 2 := congrArg Prod.snd hxy
    funext i
    fin_cases i
    · exact (hs _ hx).trans (hs _ hy).symm
    · exact h₁
    · exact h₂

theorem sum_sq_shifted_triple {ℓ a M : ℝ} (hℓ : 1 ≤ ℓ) (ha : 1 ≤ a)
    {s : Finset (Fin 3 → ℤ)} (hs : ∀ x ∈ s, x 0 = 0) (ξ : Triple)
    {f : Triple → ℝ} (hf : ∀ x, |f x| ≤ M)
    (hh : ∀ x, f x ≠ 0 → diameter (x 0) (x 1) (x 2) ≤ 2*ℓ ∧
      minGap (x 0) (x 1) (x 2) ≤ 4*a) :
    (∑ x ∈ s, (f (fun i => (x i : ℝ) + ξ i))^2) ≤ 135*a*ℓ*M^2 := by
  classical
  let g := fun x : Fin 3 → ℤ => f (fun i => (x i : ℝ) + ξ i)
  let t := s.filter fun x => g x ≠ 0
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hc : (t.card : ℝ) ≤ 135*a*ℓ :=
    card_shifted_triple hℓ ha (fun x hx => hs x (ht hx)) ξ
      (fun x hx => hh _ (Finset.mem_filter.mp hx).2)
  change (∑ x ∈ s, (g x)^2) ≤ _
  rw [← Finset.sum_subset ht (show ∀ x ∈ s, x ∉ t → (g x)^2 = 0 from by
    intro x hx hn
    have h : g x = 0 := by_contradiction fun hh => hn (Finset.mem_filter.mpr ⟨hx,hh⟩)
    rw [h,zero_pow (by decide : 2 ≠ 0)])]
  have he (x : Fin 3 → ℤ) : (g x)^2 ≤ M^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf _) _
  refine (Finset.sum_le_sum (s := t) (fun x _ => he x)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem weightedRatio_zero_sq (n : ℕ) : (weightedRatio 0 ^ n)^2 = ((2:ℝ)^n)⁻¹ := by
  have he : weightedRatio 0 ^ n = decay n := by rw [weightedRatio_nat,sub_zero,decay]
  rw [he,decay_sq]

end Hubbard.Line.Cubic
