module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Module
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Finite sums for the cubic replacement on the integer line

A window contains the support and its left neighbours. There is no
periodic boundary condition or restriction on the diameter of the support.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.Cubic

abbrev Kernel := ℤ → ℤ → ℤ → ℂ

structure Symmetric (G : Kernel) : Prop where
  swap (i j k : ℤ) : G i j k = G j i k
  cycle (i j k : ℤ) : G i j k = G k i j

/-- The window can be enlarged at will. -/
def Covers (s : Finset ℤ) (G : Kernel) : Prop :=
  ∀ i j k, G i j k ≠ 0 → i ∈ s ∧ i-1 ∈ s

variable {s : Finset ℤ} {G : Kernel}

/-- Every finitely supported coefficient admits a common window. -/
theorem exists_window (h : Set.Finite {t : ℤ × ℤ × ℤ | G t.1 t.2.1 t.2.2 ≠ 0}) :
    ∃ s, Covers s G := by
  refine ⟨h.toFinset.image Prod.fst ∪ h.toFinset.image (fun t => t.1-1), ?_⟩
  intro i j k hij
  have hm : (i,j,k) ∈ h.toFinset := h.mem_toFinset.mpr hij
  exact ⟨Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨_,hm,rfl⟩)),
    Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨_,hm,rfl⟩))⟩

theorem Covers.second (hs : Covers s G) (hG : Symmetric G)
    (i j k : ℤ) (h : G i j k ≠ 0) : j ∈ s ∧ j-1 ∈ s :=
  hs j i k ((hG.swap i j k) ▸ h)

theorem Covers.third (hs : Covers s G) (hG : Symmetric G)
    (i j k : ℤ) (h : G i j k ≠ 0) : k ∈ s ∧ k-1 ∈ s :=
  hs k i j ((hG.cycle i j k) ▸ h)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem shift (f : ℤ → ℂ) (v : ℤ → V)
    (hf : ∀ i, f i ≠ 0 → i ∈ s ∧ i-1 ∈ s) :
    ∑ i ∈ s, f i • v (i-1) = ∑ i ∈ s, f (i+1) • v i := by
  have cut (g : ℤ → ℂ) (u : ℤ → V) :
      ∑ i ∈ s, g i • u i = ∑ i ∈ s with g i ≠ 0, g i • u i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : g i = 0 <;> simp [hi]
  rw [cut f (fun i => v (i-1)), cut (fun i => f (i+1)) v]
  refine Finset.sum_bij' (fun i _ => i-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨(hf i h).2, by simpa using h⟩
  · intro i hi
    have h := (Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨(hf (i+1) h).1,h⟩
  · intro i _; simp
  · intro i _; simp
  · intro i _; simp

theorem difference (f : ℤ → ℂ) (v : ℤ → V)
    (hf : ∀ i, f i ≠ 0 → i ∈ s ∧ i-1 ∈ s) :
    ∑ i ∈ s, f i • (v (i-1) - v i) = ∑ i ∈ s, (f (i+1)-f i) • v i := by
  simp only [smul_sub, sub_smul, Finset.sum_sub_distrib, shift f v hf]

theorem difference_rev (f : ℤ → ℂ) (v : ℤ → V)
    (hf : ∀ i, f i ≠ 0 → i ∈ s ∧ i-1 ∈ s) :
    ∑ i ∈ s, f i • (v i - v (i-1)) = ∑ i ∈ s, (f i-f (i+1)) • v i := by
  simp only [smul_sub, sub_smul, Finset.sum_sub_distrib, shift f v hf]

def sign (x y : ℤ) : ℂ := if x < y then 1 else if y < x then -1 else 0

def F (G : Kernel) (x k : ℤ) : ℂ := G x (x+1) k
def diff (G : Kernel) (x y k : ℤ) : ℂ := G (x+1) y k - G x y k

/-- The first coefficient in (cdiff) vanishes on the current bond. -/
def off (G : Kernel) (x y k : ℤ) : ℂ :=
  if y = x ∨ y = x+1 then 0 else sign x y * diff G x y k

def L (s : Finset ℤ) (G : Kernel) (g : ℤ → ℂ) (x : ℤ) : ℂ :=
  ∑ k ∈ s, ∑ y ∈ s, sign x y * G x y k * g (k-y)

def pair (s : Finset ℤ) (G : Kernel) (g : ℤ → ℂ) (x : ℤ) : ℂ :=
  ∑ k ∈ s, (G (x+1) x k * g (k-x) + G x (x+1) k * g (k-x-1))

theorem Covers.L_support (hs : Covers s G) (g : ℤ → ℂ) (x : ℤ)
    (hx : L s G g x ≠ 0) : x ∈ s ∧ x-1 ∈ s := by
  by_contra h
  have hz (y k : ℤ) : G x y k = 0 := by
    by_contra h'
    exact h (hs x y k h')
  exact hx (by simp [L,hz])

/-- Both contact terms have a plus sign. No positivity or evenness of
the covariance is used. -/
theorem cancel_at (G : Kernel) (g : ℤ → ℂ) (x y k : ℤ) :
    off G x y k * g (k-y) - sign (x+1) y * G (x+1) y k * g (k-y) +
      sign x y * G x y k * g (k-y) =
    (if y = x then G (x+1) x k * g (k-x) else 0) +
    (if y = x+1 then G x (x+1) k * g (k-x-1) else 0) := by
  by_cases h : y = x
  · subst y
    simp [off,sign]
  by_cases h' : y = x+1
  · subst y
    simp [off,sign,show k-(x+1) = k-x-1 by omega]
  rcases lt_or_ge y x with hy | hy
  · simp [off,sign,diff,h,h',hy,show ¬ x < y by omega,show y < x+1 by omega,
      show ¬ x+1 < y by omega]
    ring
  · simp [off,sign,diff,h,h',show x < y by omega,show x+1 < y by omega]
    ring

/-- The full finite-sum identity (cancel), including x outside the window. -/
theorem cancel (hs : Covers s G) (hG : Symmetric G) (g : ℤ → ℂ) (x : ℤ) :
    (∑ k ∈ s, ∑ y ∈ s, off G x y k * g (k-y)) - L s G g (x+1) + L s G g x =
      pair s G g x := by
  unfold L pair
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, cancel_at]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  have h₁ : x ∉ s → G (x+1) x k = 0 := by
    intro hn
    by_contra h
    exact hn (hs.second hG _ _ _ h).1
  have h₂ : x+1 ∉ s → G x (x+1) k = 0 := by
    intro hn
    by_contra h
    exact hn (hs.second hG _ _ _ h).1
  split_ifs with hx hy hy <;> simp_all

end Hubbard.Line.Cubic
