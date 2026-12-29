module

public import Hubbard.CubicDerivativeCost
public import Hubbard.CubicProductRule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dimension-free product estimate at the barycentre

The derivative bound is propagated word by word. Summing at fixed
length yields the exact binomial convolution. In the weighted sum a
binomial coefficient is absorbed by the two factorials.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
open Finset
namespace Hubbard.Line.Cubic

variable {ι : Type} {H : List (Fin 3) → ℝ} {A : List (Option ι) → ℝ}
  {σ M N : ℝ}

def productCost : (List (Fin 3) → ℝ) → (List (Option ι) → ℝ) →
    List (Fin 3 ⊕ ι) → ℝ
  | H,A,[] => H [] * A []
  | H,A,(.inl i)::w => productCost (prefixCost H i) A w +
      (1/3:ℝ) * productCost H (prefixCost A none) w
  | H,A,(.inr i)::w => productCost H (prefixCost A (some i)) w

theorem productCost_nonneg (hh : ∀ w, 0 ≤ H w) (ha : ∀ w, 0 ≤ A w) (w : List (Fin 3 ⊕ ι)) :
    0 ≤ productCost H A w := by
  induction w generalizing H A with
  | nil => exact mul_nonneg (hh _) (ha _)
  | cons i w ih =>
    cases i with
    | inl i =>
      rw [productCost]
      exact add_nonneg (ih (fun _ => hh _) ha)
        (mul_nonneg (by norm_num) (ih hh (fun _ => ha _)))
    | inr i => exact ih hh (fun _ => ha _)

variable [Fintype ι]

theorem rowSum_productCost_succ (H : List (Fin 3) → ℝ) (A : List (Option ι) → ℝ)
    (n : ℕ) :
    rowSum (n+1) (productCost H A) =
      (∑ i, rowSum n (productCost (prefixCost H i) A)) +
      ∑ i, rowSum n (productCost H (prefixCost A i)) := by
  rw [rowSum_succ,Fintype.sum_sum_type,Fintype.sum_option]
  simp only [productCost,rowSum_add,rowSum_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem rowSum_productCost (H : List (Fin 3) → ℝ) (A : List (Option ι) → ℝ) (n : ℕ) :
    rowSum n (productCost H A) =
      ∑ ij ∈ antidiagonal n, (n.choose ij.1 : ℝ) * (rowSum ij.1 H * rowSum ij.2 A) := by
  induction n generalizing H A with
  | zero => simp [productCost]
  | succ n ih =>
    rw [rowSum_productCost_succ, Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => rowSum i H * rowSum j A) n, add_comm]
    simp_rw [ih]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [rowSum_succ, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ij hij => ?_
      have he : n.choose ij.1 = n.choose ij.2 := by
        have hm := Finset.mem_antidiagonal.mp hij
        rw [← hm, Nat.choose_symm_add]
      rw [he,rowSum_succ,← Finset.mul_sum,← Finset.sum_mul]
      rfl

theorem factor_choose (hσ : 0 ≤ σ) (i j : ℕ) :
    factor σ (i+j) * ((i+j).choose i : ℝ) ≤ factor σ i * factor σ j := by
  have h₀ : 0 < (i.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h₁ : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h₂ : 1 ≤ ((i+j).choose j : ℝ) := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left j i))
  have h₃ : 0 < ((i+j).choose j : ℝ) := by linarith
  rw [Nat.choose_symm_add,factor,factor,factor,pow_add,
    ← Nat.add_choose_mul_factorial_mul_factorial, Nat.cast_mul, Nat.cast_mul]
  field_simp
  exact le_mul_of_one_le_right (by positivity) h₂

theorem charge_productCost (hh : MassBound σ H M) (ha : MassBound σ A N) (n : ℕ) :
    charge σ (productCost H A) n ≤
      ∑ ij ∈ antidiagonal n, charge σ H ij.1 * charge σ A ij.2 := by
  rw [charge,rowSum_productCost,Finset.mul_sum]
  refine Finset.sum_le_sum fun ij hij => ?_
  have hw : factor σ n * (n.choose ij.1:ℝ) ≤ factor σ ij.1 * factor σ ij.2 := by
    rw [← Finset.mem_antidiagonal.mp hij]
    exact factor_choose hh.radius.le _ _
  refine le_trans (le_of_eq (mul_assoc _ _ _).symm) ?_
  refine (mul_le_mul_of_nonneg_right hw (mul_nonneg
    (rowSum_nonneg hh.nonneg _) (rowSum_nonneg ha.nonneg _))).trans_eq ?_
  unfold charge
  ring

theorem MassBound.product (hh : MassBound σ H M) (ha : MassBound σ A N) :
    MassBound σ (productCost H A) (M*N) := by
  have hp := hh.summable.mul_of_nonneg ha.summable hh.charge_pos ha.charge_pos
  have hs := summable_sum_mul_antidiagonal_of_summable_mul hp
  have h₀ := productCost_nonneg hh.nonneg ha.nonneg
  have hb := Summable.of_nonneg_of_le (charge_nonneg hh.radius.le h₀)
    (charge_productCost hh ha) hs
  refine ⟨hh.radius,h₀,hb,(hb.tsum_le_tsum (charge_productCost hh ha) hs).trans ?_⟩
  rw [← hh.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal ha.summable hp]
  exact mul_le_mul hh.total ha.total (tsum_nonneg ha.charge_pos) hh.mass_nonneg

variable [DecidableEq ι] {h : (Fin 3 → ℝ) → ℝ} {f : (Option ι → ℝ) → ℝ}

theorem jet_insert_grid (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f)
    (hH : ∀ w, GridBound 0 (jet w h) (H w))
    (hA : ∀ w, GridBound none (jet w f) (A w)) (w : List (Fin 3 ⊕ ι)) :
    GridBound (.inl 0) (jet w (insertTriple h f)) (productCost H A w) := by
  induction w generalizing h f H A with
  | nil => exact (hH []).insertTriple (hA [])
  | cons i w ih =>
    cases i with
    | inl i =>
      have h₁ := partialAt_smooth hh i
      have h₂ := partialAt_smooth hf none
      have h₃ := insertTriple_smooth hh h₂
      have hsm : ContDiff ℝ ∞ ((1/3:ℝ) • insertTriple h (partialAt none f)) :=
        contDiff_const.mul h₃
      rw [jet_cons,partialAt_insert_inl hh hf,jet_add (insertTriple_smooth h₁ hf)
        hsm,jet_smul h₃,productCost]
      have h₄ := (ih (H := prefixCost H i) h₁ hf (fun w => hH (i::w)) hA).add
        ((ih (A := prefixCost A none) hh h₂ hH (fun w => hA (none::w))).smul (1/3))
      rwa [abs_of_pos (by norm_num : 0 < (1/3:ℝ))] at h₄
    | inr i =>
      rw [jet_cons,partialAt_insert_inr hh hf,productCost]
      exact ih hh (partialAt_smooth hf _) hH (fun w => hA (some i::w))

theorem CoeffBound.insertTriple (hh : CoeffBound 0 σ h M) (hf : CoeffBound none σ f N) :
    CoeffBound (.inl 0) σ (Cubic.insertTriple h f) (M*N) := by
  obtain ⟨H,hH,hg⟩ := hh.majorant
  obtain ⟨A,hA,ha⟩ := hf.majorant
  exact ⟨insertTriple_smooth hh.smooth hf.smooth,hh.stationary.insertTriple hf.stationary,
    _,hH.product hA,jet_insert_grid hh.smooth hf.smooth hg ha⟩

end Hubbard.Line.Cubic
