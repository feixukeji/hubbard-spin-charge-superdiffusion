module

public import Hubbard.CubicBarycenter
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summable majorants for all ordered partial derivatives

An admissible majorant gives a shifted grid estimate at each word of
coordinate derivatives. Summability is part of the bound. The norm
inequalities can thus be used without making any choice of a maximizer.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {A B : List ι → ℝ} {σ τ M N : ℝ}

def rowSum : ℕ → (List ι → ℝ) → ℝ
  | 0, A => A []
  | n+1, A => ∑ i : ι, rowSum n (fun w => A (i::w))

@[simp] theorem rowSum_zero (A : List ι → ℝ) : rowSum 0 A = A [] := rfl

theorem rowSum_succ (n : ℕ) (A : List ι → ℝ) :
    rowSum (n+1) A = ∑ i : ι, rowSum n (fun w => A (i::w)) := rfl

theorem rowSum_nonneg (h : ∀ w, 0 ≤ A w) (n : ℕ) : 0 ≤ rowSum n A := by
  induction n generalizing A with
  | zero => exact h []
  | succ n ih => exact Finset.sum_nonneg fun _ _ => ih (fun _ => h _)

theorem rowSum_add (A B : List ι → ℝ) (n : ℕ) :
    rowSum n (fun w => A w + B w) = rowSum n A + rowSum n B := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
    rw [rowSum_succ, rowSum_succ n A, rowSum_succ n B, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => ih _ _

theorem rowSum_mul (A : List ι → ℝ) (c : ℝ) (n : ℕ) :
    rowSum n (fun w => c * A w) = c * rowSum n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [rowSum_succ, rowSum_succ n A, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => ih _

theorem rowSum_length (f : ℕ → ℝ) (n : ℕ) :
    rowSum (ι := ι) n (fun w => f w.length) = (Fintype.card ι : ℝ)^n * f n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    have he := ih (fun k => f (k+1))
    rw [rowSum_succ]
    simp only [List.length_cons,he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,pow_succ]
    ring

theorem rowSum_map (A : List ι → ℝ) (e : ι ≃ κ) (n : ℕ) :
    rowSum n (fun w => A (w.map e.symm)) = rowSum n A := by
  induction n generalizing A with
  | zero => rfl
  | succ n ih =>
    rw [rowSum_succ, rowSum_succ n A]
    exact Fintype.sum_equiv e.symm _ _ fun i => ih (fun w => A (e.symm i :: w))

def factor (σ : ℝ) (n : ℕ) := σ^n / (n.factorial : ℝ)^2

def charge (σ : ℝ) (A : List ι → ℝ) (n : ℕ) := factor σ n * rowSum n A

theorem factor_nonneg (hσ : 0 ≤ σ) (n : ℕ) : 0 ≤ factor σ n := by
  unfold factor
  positivity

theorem charge_nonneg (hσ : 0 ≤ σ) (hA : ∀ w, 0 ≤ A w) (n : ℕ) : 0 ≤ charge σ A n :=
  mul_nonneg (factor_nonneg hσ n) (rowSum_nonneg hA n)

@[simp] theorem charge_zero (σ : ℝ) (A : List ι → ℝ) : charge σ A 0 = A [] := by
  simp [charge,factor]

structure MassBound (σ : ℝ) (A : List ι → ℝ) (M : ℝ) : Prop where
  radius : 0 < σ
  nonneg : ∀ w, 0 ≤ A w
  summable : Summable (charge σ A)
  total : ∑' n, charge σ A n ≤ M

namespace MassBound

theorem charge_pos (h : MassBound σ A M) : ∀ n, 0 ≤ charge σ A n :=
  charge_nonneg h.radius.le h.nonneg

theorem at_order (h : MassBound σ A M) (n : ℕ) : charge σ A n ≤ M :=
  (h.summable.le_tsum n (fun i _ => h.charge_pos i)).trans h.total

theorem degree_zero (h : MassBound σ A M) : A [] ≤ M := by
  simpa using h.at_order 0

theorem mass_nonneg (h : MassBound σ A M) : 0 ≤ M :=
  (h.nonneg []).trans h.degree_zero

theorem mono (h : MassBound σ A M) (hm : M ≤ N) : MassBound σ A N :=
  ⟨h.radius,h.nonneg,h.summable,h.total.trans hm⟩

theorem shrink (h : MassBound σ A M) (ht : 0 < τ) (hle : τ ≤ σ) : MassBound τ A M := by
  have hl (n : ℕ) : charge τ A n ≤ charge σ A n :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ ht.le hle n) (sq_nonneg _))
      (rowSum_nonneg h.nonneg n)
  have hs := Summable.of_nonneg_of_le (charge_nonneg ht.le h.nonneg) hl h.summable
  exact ⟨ht,h.nonneg,hs,(hs.tsum_le_tsum hl h.summable).trans h.total⟩

theorem smul (h : MassBound σ A M) {c : ℝ} (hc : 0 ≤ c) :
    MassBound σ (fun w => c * A w) (c*M) := by
  have he : charge σ (fun w => c * A w) = fun n => c * charge σ A n := by
    funext n
    rw [charge,charge,rowSum_mul]
    ring
  refine ⟨h.radius,fun w => mul_nonneg hc (h.nonneg w), by rw [he]; exact h.summable.mul_left c, ?_⟩
  rw [he, tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.total hc

theorem add (h : MassBound σ A M) (k : MassBound σ B N) :
    MassBound σ (fun w => A w + B w) (M+N) := by
  have he : charge σ (fun w => A w + B w) = fun n => charge σ A n + charge σ B n := by
    funext n
    rw [charge,charge,charge,rowSum_add,mul_add]
  refine ⟨h.radius,fun w => add_nonneg (h.nonneg w) (k.nonneg w),
    by rw [he]; exact h.summable.add k.summable, ?_⟩
  rw [he, h.summable.tsum_add k.summable]
  exact add_le_add h.total k.total

theorem rename (h : MassBound σ A M) (e : ι ≃ κ) :
    MassBound σ (fun w => A (w.map e.symm)) M := by
  have he : charge σ (fun w => A (w.map e.symm)) = charge σ A := by
    funext n
    rw [charge, charge, rowSum_map]
  exact ⟨h.radius,fun _ => h.nonneg _, by rw [he]; exact h.summable, by rw [he]; exact h.total⟩

end MassBound

variable [DecidableEq ι] {a : ι} {f g : (ι → ℝ) → ℝ}

structure CoeffBound (a : ι) (σ : ℝ) (f : (ι → ℝ) → ℝ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  stationary : Stationary f
  majorant : ∃ A, MassBound σ A M ∧ ∀ w, GridBound a (jet w f) (A w)

namespace CoeffBound

theorem grid (h : CoeffBound a σ f M) : GridBound a f M := by
  obtain ⟨_,hA,hg⟩ := h.majorant
  exact (hg []).mono hA.degree_zero

theorem nonneg (h : CoeffBound a σ f M) : 0 ≤ M := h.grid.nonneg

theorem mono (h : CoeffBound a σ f M) (hm : M ≤ N) : CoeffBound a σ f N := by
  obtain ⟨A,hA,hg⟩ := h.majorant
  exact ⟨h.smooth,h.stationary,A,hA.mono hm,hg⟩

theorem shrink (h : CoeffBound a σ f M) (ht : 0 < τ) (hle : τ ≤ σ) :
    CoeffBound a τ f M := by
  obtain ⟨A,hA,hg⟩ := h.majorant
  exact ⟨h.smooth,h.stationary,A,hA.shrink ht hle,hg⟩

theorem rebase (h : CoeffBound a σ f M) (b : ι) : CoeffBound b σ f M := by
  obtain ⟨A,hA,hg⟩ := h.majorant
  refine ⟨h.smooth,h.stationary,A,hA,fun w => (hg w).rebase ?_ b⟩
  have hs := h.smooth
  have ht := h.stationary
  clear hg h
  induction w generalizing f with
  | nil => exact ht
  | cons i w ih => exact ih (partialAt_smooth hs i) (ht.partialAt hs i)

theorem smul (h : CoeffBound a σ f M) (c : ℝ) : CoeffBound a σ (c • f) (|c| * M) := by
  obtain ⟨A,hA,hg⟩ := h.majorant
  refine ⟨contDiff_const.mul h.smooth,fun x t => congrArg (c * ·) (h.stationary x t),
    _,hA.smul (abs_nonneg c),fun w => ?_⟩
  rw [jet_smul h.smooth]
  exact (hg w).smul c

theorem add (h : CoeffBound a σ f M) (k : CoeffBound a σ g N) :
    CoeffBound a σ (f+g) (M+N) := by
  obtain ⟨A,hA,hg⟩ := h.majorant
  obtain ⟨B,hB,hk⟩ := k.majorant
  refine ⟨h.smooth.add k.smooth,fun x t =>
    congrArg₂ (· + ·) (h.stationary x t) (k.stationary x t),_,hA.add hB,fun w => ?_⟩
  rw [jet_add h.smooth k.smooth]
  exact (hg w).add (hk w)

end CoeffBound
end Hubbard.Line.Cubic
