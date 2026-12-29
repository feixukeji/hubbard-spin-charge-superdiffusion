module

public import Hubbard.CubicJet
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform square sums over all shifted lattices

A bound is tested on every finite subset of a transversal. This avoids
silently assigning the value zero to a divergent series. The anchor can
be changed because the coefficient is invariant under real translations.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {ι κ : Type} {a b : ι} {f g : (ι → ℝ) → ℝ} {M N : ℝ}

def Stationary (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (x : ι → ℝ) (t : ℝ), f (fun i => x i + t) = f x

def SpanBound (D : ℝ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ x, f x ≠ 0 → ∀ i j, |x i - x j| ≤ D

def sample (x : ι → ℤ) (ξ : ι → ℝ) (i : ι) := (x i : ℝ) + ξ i

structure GridBound (a : ι) (f : (ι → ℝ) → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound : ∀ s : Finset (ι → ℤ), (∀ x ∈ s, x a = 0) → ∀ ξ : ι → ℝ,
    (∑ x ∈ s, f (sample x ξ) ^ 2) ≤ M ^ 2

theorem GridBound.samples {α : Type} (h : GridBound a f M)
    (s : Finset α) (x : α → ι → ℤ) (hi : Set.InjOn x s)
    (ha : ∀ i ∈ s, x i a = 0) (ξ : ι → ℝ) :
    (∑ i ∈ s, f (sample (x i) ξ) ^ 2) ≤ M ^ 2 := by
  classical
  have hb := h.bound (s.image x) (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    exact ha i hi) ξ
  rwa [Finset.sum_image hi] at hb

theorem GridBound.rebase (h : GridBound a f M) (hf : Stationary f) (b : ι) :
    GridBound b f M := by
  refine ⟨h.nonneg, fun s hs ξ => ?_⟩
  let y (x : ι → ℤ) (i : ι) := x i - x a
  have hi : Set.InjOn y s := by
    intro x hx z hz he
    have h₀ : x a = z a := by
      simpa [y, hs x hx, hs z hz] using congrFun he b
    funext i
    have hi' : x i - x a = z i - z a := congrFun he i
    rw [h₀] at hi'
    exact sub_left_inj.mp hi'
  refine le_trans (le_of_eq ?_) (h.samples s y hi (by simp [y]) ξ)
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : sample (y x) ξ = fun i => sample x ξ i + -(x a : ℝ) := by
    funext i
    simp only [sample, y, Int.cast_sub]
    ring
  rw [he,hf]

theorem GridBound.value (h : GridBound a f M) (x : ι → ℝ) :
    |f x| ≤ M := by
  have hb := h.bound {0} (by simp) x
  simp only [Finset.sum_singleton, show sample 0 x = x by ext i; simp [sample]] at hb
  exact abs_le.mpr (abs_le_of_sq_le_sq' hb h.nonneg)

theorem GridBound.mono (h : GridBound a f M) (hm : M ≤ N) : GridBound a f N :=
  ⟨h.nonneg.trans hm, fun s hs ξ => (h.bound s hs ξ).trans (pow_le_pow_left₀ h.nonneg hm 2)⟩

theorem gridBound_zero (a : ι) : GridBound a 0 0 :=
  ⟨le_rfl, by simp⟩

theorem GridBound.smul (h : GridBound a f M) (c : ℝ) :
    GridBound a (c • f) (|c| * M) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.nonneg, fun s hs ξ => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, sq_abs, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.bound s hs ξ) (sq_nonneg _)

theorem GridBound.add (h : GridBound a f M) (k : GridBound a g N) :
    GridBound a (f + g) (M + N) := by
  refine ⟨add_nonneg h.nonneg k.nonneg, fun s hs ξ => ?_⟩
  let u (x : ι → ℤ) := f (sample x ξ)
  let v (x : ι → ℤ) := g (sample x ξ)
  have hu : (∑ x ∈ s, u x ^ 2) ≤ M ^ 2 := h.bound s hs ξ
  have hv : (∑ x ∈ s, v x ^ 2) ≤ N ^ 2 := k.bound s hs ξ
  have hc : (∑ x ∈ s, u x * v x) ^ 2 ≤ (M * N)^2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq s u v).trans
      ((mul_le_mul hu hv (by positivity) (sq_nonneg _)).trans_eq (mul_pow ..).symm)
  have ht := le_of_sq_le_sq hc (mul_nonneg h.nonneg k.nonneg)
  change (∑ x ∈ s, (u x + v x)^2) ≤ _
  simp only [add_sq, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

end Hubbard.Line.Cubic
