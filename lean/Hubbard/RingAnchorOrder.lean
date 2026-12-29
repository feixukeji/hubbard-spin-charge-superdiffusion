module

public import Hubbard.RingAnchor
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Reduction of labelled anchor sums to orders

An increasing tuple `x` has labels in order `σ` when the original labelled
configuration is `x ∘ σ.symm`. These images of good tuples are disjoint.
Applying their counting error to the constant function also bounds the
number of omitted configurations.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.RingAnchor
open Finset

variable {L p : ℕ}

def labelled (L : ℕ) (d : Fin p → ℕ) (σ : Equiv.Perm (Fin p)) :=
  (Good L (d ∘ σ)).image fun x => x ∘ σ.symm

def covered (L : ℕ) (d : Fin p → ℕ) := univ.biUnion (labelled L d)

theorem labelled_disjoint (L : ℕ) (d : Fin p → ℕ) :
    Set.PairwiseDisjoint (↑(univ : Finset (Equiv.Perm (Fin p)))) (labelled L d) := by
  intro σ _ τ _ hστ
  refine disjoint_left.mpr fun f hf hg => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hf
  obtain ⟨y, hy, he⟩ := mem_image.mp hg
  have hm := (mem_Good _ _ |>.mp hx).1
  have hn := (mem_Good _ _ |>.mp hy).1
  have hv (i : Fin p) : y (τ.symm (σ i)) = x i := by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun he (σ i)
  have ht : StrictMono (τ.symm ∘ σ) := by
    intro i j hij
    apply hn.lt_iff_lt.mp
    simpa only [Function.comp_apply, hv] using hm hij
  have hs : (univ : Finset (Fin p)).card = p := by simp
  have hid : τ.symm ∘ σ = id :=
    (orderEmbOfFin_unique hs (fun _ => mem_univ _) ht).trans
      (orderEmbOfFin_unique hs (fun _ => mem_univ _) strictMono_id).symm
  apply hστ
  apply Equiv.ext
  intro i
  apply τ.symm.injective
  rw [Equiv.symm_apply_apply]
  exact congrFun hid i

private theorem relabel_injective (σ : Equiv.Perm (Fin p)) :
    Function.Injective (fun x : Fin p → Fin L => x ∘ σ.symm) := by
  intro x y h
  funext i
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun h (σ i)

private def loss (L : ℕ) (d : Fin p → ℕ) :=
  (p : ℝ) * (2 * (∑ i, (d i : ℝ)) + p) * (L : ℝ)^(p-1)

private theorem covered_error (d : Fin p → ℕ) (F : (Fin p → Fin L) → ℂ)
    (G : Equiv.Perm (Fin p) → ℂ) (hG : ∀ σ, ‖G σ‖ ≤ 1)
    (hon : ∀ σ : Equiv.Perm (Fin p), ∀ x ∈ Good L (d ∘ σ), F (x ∘ σ.symm) = G σ) :
    ‖(∑ f ∈ covered L d, F f) - ((L : ℂ)^p / p.factorial) * ∑ σ, G σ‖ ≤ loss L d := by
  have hsum (σ : Equiv.Perm (Fin p)) :
      ∑ f ∈ labelled L d σ, F f = ((Good L (d ∘ σ)).card : ℂ) * G σ := by
    rw [labelled, sum_image (relabel_injective σ).injOn, sum_congr rfl (hon σ), sum_const,
      nsmul_eq_mul]
  have hf : (p.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero p
  rw [covered, sum_biUnion (labelled_disjoint L d)]
  simp only [hsum, Finset.mul_sum, ← sum_sub_distrib, ← sub_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin p), loss L d / (p.factorial : ℝ) := by
      refine sum_le_sum fun σ _ => ?_
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hG σ)).trans ?_
      have h := card_error L (d ∘ σ)
      have he : ∑ i, ((d ∘ σ) i : ℝ) = ∑ i, (d i : ℝ) :=
        Equiv.sum_comp σ (fun i => (d i : ℝ))
      rw [he] at h
      have hc : ((Good L (d ∘ σ)).card : ℂ) - (L : ℂ)^p / p.factorial =
          ((((Good L (d ∘ σ)).card : ℝ) - (L : ℝ)^p / p.factorial : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hc, Complex.norm_real, Real.norm_eq_abs]
      exact h
    _ = loss L d := by
      rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ hf]

/-- The count lost outside all separated orders is bounded by the very
same error as the sum on the good orders, by testing with `F = G = 1`. -/
private theorem uncovered_error (d : Fin p → ℕ) (F : (Fin p → Fin L) → ℂ)
    (hF : ∀ f, ‖F f‖ ≤ 1) : ‖∑ f ∈ (covered L d)ᶜ, F f‖ ≤ loss L d := by
  have he := covered_error (L := L) d (fun _ => 1) (fun _ => 1) (by simp)
    (fun _ _ _ => rfl)
  have hcount : (L : ℂ)^p / p.factorial * (∑ _σ : Equiv.Perm (Fin p), (1 : ℂ)) =
      ∑ _f : Fin p → Fin L, (1 : ℂ) := by
    simp only [sum_const, card_univ, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_pow]
    exact div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero p)
  rw [hcount, norm_sub_rev, ← sum_add_sum_compl (covered L d), add_sub_cancel_left] at he
  refine (norm_sum_le ..).trans ((sum_le_sum fun f _ => hF f).trans ?_)
  simpa only [sum_const, nsmul_eq_mul, mul_one, Complex.norm_natCast] using he

/-- A labelled sum with arbitrary bounded values off the good configurations.
The convention is that `σ i` is the label of the `i`-th anchor in increasing order. -/
theorem order_bound (_hL : 1 ≤ L) (_hp : 1 ≤ p) (d : Fin p → ℕ)
    (F : (Fin p → Fin L) → ℂ) (G : Equiv.Perm (Fin p) → ℂ)
    (hF : ∀ f, ‖F f‖ ≤ 1) (hG : ∀ σ, ‖G σ‖ ≤ 1)
    (hon : ∀ σ : Equiv.Perm (Fin p), ∀ x ∈ Good L (d ∘ σ), F (x ∘ σ.symm) = G σ) :
    ‖(∑ f, F f) - ((L : ℂ)^p / p.factorial) * ∑ σ, G σ‖ ≤
      2 * (p : ℝ) * (2 * (∑ i, (d i : ℝ)) + p) * (L : ℝ)^(p-1) := by
  rw [← sum_add_sum_compl (covered L d) F, add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add (covered_error d F G hG hon)
    (uncovered_error d F hF)).trans_eq ?_)
  unfold loss
  ring

private theorem margin_product (d : Fin p → ℕ) :
    2 * (∑ i, (d i : ℝ)) + p ≤ ((p : ℝ)+2) * ∏ i, (1+(d i : ℝ)) := by
  have he (s : Finset (Fin p)) : 1 + (∑ i ∈ s, (d i : ℝ)) ≤ ∏ i ∈ s, (1+(d i : ℝ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi, prod_insert hi]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
      have h : 0 ≤ ∑ j ∈ s, (d j : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (d i)) h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he univ) (by positivity))
  have h : 0 ≤ ∑ i, (d i : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p) h]

variable {α : Type*} [Fintype α]

/-- The total absolute error with the displacement weights. Each factor
needs only its mass and first margin moment. -/
theorem weighted_error (hL : 1 ≤ L) (hp : 1 ≤ p) (D : Fin p → α → ℕ) (w : Fin p → α → ℂ)
    (F : (Fin p → α) → (Fin p → Fin L) → ℂ) (G : (Fin p → α) → Equiv.Perm (Fin p) → ℂ)
    (hF : ∀ r f, ‖F r f‖ ≤ 1) (hG : ∀ r σ, ‖G r σ‖ ≤ 1)
    (hon : ∀ (r : Fin p → α) (σ : Equiv.Perm (Fin p)),
      ∀ x ∈ Good L ((fun i => D i (r i)) ∘ σ), F r (x ∘ σ.symm) = G r σ) :
    (∑ r : Fin p → α, ‖(∏ i, w i (r i)) *
      ((∑ f, F r f) - ((L : ℂ)^p / p.factorial) * ∑ σ, G r σ)‖) ≤
      2 * (p : ℝ) * (p+2) * (L : ℝ)^(p-1) *
        ∏ i, ∑ u, (1 + (D i u : ℝ)) * ‖w i u‖ := by
  conv_rhs => rw [Fintype.prod_sum (fun i u => (1 + (D i u : ℝ)) * ‖w i u‖), Finset.mul_sum]
  refine sum_le_sum fun r _ => ?_
  let d := fun i => D i (r i)
  rw [norm_mul, prod_mul_distrib, norm_prod]
  have he := order_bound hL hp d (F r) (G r) (hF r) (hG r) (hon r)
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (margin_product d) (show 0 ≤ 2 * (p : ℝ) by positivity))
    (show 0 ≤ (L : ℝ)^(p-1) by positivity)
  refine (mul_le_mul_of_nonneg_left (he.trans hm) (by positivity)).trans_eq ?_
  dsimp only [d]
  ring

/-- Weighted order reduction with the common order sum factored out. -/
theorem weighted_order_bound (hL : 1 ≤ L) (hp : 1 ≤ p) (D : Fin p → α → ℕ)
    (w : Fin p → α → ℂ) (F : (Fin p → α) → (Fin p → Fin L) → ℂ)
    (G : Equiv.Perm (Fin p) → ℂ) (hF : ∀ r f, ‖F r f‖ ≤ 1) (hG : ∀ σ, ‖G σ‖ ≤ 1)
    (hon : ∀ (r : Fin p → α) (σ : Equiv.Perm (Fin p)),
      ∀ x ∈ Good L ((fun i => D i (r i)) ∘ σ), F r (x ∘ σ.symm) = G σ) :
    ‖(∑ r : Fin p → α, (∏ i, w i (r i)) * ∑ f, F r f) -
      (∏ i, ∑ u, w i u) * (((L : ℂ)^p / p.factorial) * ∑ σ, G σ)‖ ≤
      2 * (p : ℝ) * (p+2) * (L : ℝ)^(p-1) *
        ∏ i, ∑ u, (1 + (D i u : ℝ)) * ‖w i u‖ := by
  rw [Fintype.prod_sum w, Finset.sum_mul, ← sum_sub_distrib]
  simp only [← mul_sub]
  exact (norm_sum_le ..).trans (weighted_error hL hp D w F (fun _ => G) hF (fun _ => hG) hon)

end Hubbard.Line.RingAnchor
