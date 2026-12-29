module

public import Hubbard.CubicGrid
public import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Ring

/-!
# The barycentre map and its shifted square sum

The old current is at the distinguished coordinate `none`. After insertion,
the three new sites are indexed by `Fin 3` and all old spin sites by `ι`.
The old current in the inner sum is sampled at a real number.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {ι κ : Type} {a : ι} {M N : ℝ}

def rename (e : κ ≃ ι) (f : (κ → ℝ) → ℝ) (x : ι → ℝ) := f (x ∘ e)

theorem GridBound.rename {f : (ι → ℝ) → ℝ} (h : GridBound a f M) (e : ι ≃ κ) :
    GridBound (e a) (Cubic.rename e f) M := by
  refine ⟨h.nonneg, fun s hs ξ =>
    h.samples s (fun x => x ∘ e) ?_ hs (ξ ∘ e)⟩
  intro x _ y _ he
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  exact congrFun he j

def firstThree (x : Fin 3 ⊕ ι → ℝ) := x ∘ Sum.inl

def bary (y : Fin 3 → ℝ) := (y 0 + y 1 + y 2) / 3

def collapse (x : Fin 3 ⊕ ι → ℝ) : Option ι → ℝ :=
  fun i => Option.elim i (bary (firstThree x)) (x ∘ Sum.inr)

def insertTriple (h : (Fin 3 → ℝ) → ℝ) (f : (Option ι → ℝ) → ℝ)
    (x : Fin 3 ⊕ ι → ℝ) := h (firstThree x) * f (collapse x)

theorem Stationary.rename {f : (ι → ℝ) → ℝ} (hf : Stationary f) (e : ι ≃ κ) :
    Stationary (Cubic.rename e f) := fun x t => hf (x ∘ e) t

theorem Stationary.partialAt [Fintype ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hf : Stationary f) (hs : ContDiff ℝ ∞ f) (i : ι) : Stationary (Cubic.partialAt i f) := by
  intro x t
  let u : ι → ℝ := fun _ => t
  have ht := (hs.differentiable (by simp) (x+u)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).add_const u)
  have he : f ∘ (fun y => id y + u) = f := funext fun y => hf y t
  rw [he] at ht
  exact congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) ht.fderiv.symm

variable {h : (Fin 3 → ℝ) → ℝ} {f : (Option ι → ℝ) → ℝ}

theorem Stationary.insertTriple (hh : Stationary h) (hf : Stationary f) :
    Stationary (Cubic.insertTriple h f) := by
  intro x t
  have he : collapse (fun i => x i + t) = fun i => collapse x i + t := by
    funext i
    cases i with
    | none =>
      change ((x (.inl 0) + t) + (x (.inl 1) + t) + (x (.inl 2) + t)) / 3 =
        (x (.inl 0) + x (.inl 1) + x (.inl 2)) / 3 + t
      ring
    | some => rfl
  exact congrArg₂ (· * ·) (hh (firstThree x) t) (by rw [he,hf])

theorem GridBound.insertTriple (hh : GridBound 0 h M) (hf : GridBound none f N) :
    GridBound (.inl 0) (Cubic.insertTriple h f) (M*N) := by
  classical
  refine ⟨mul_nonneg hh.nonneg hf.nonneg, fun s hs ξ => ?_⟩
  let left (x : Fin 3 ⊕ ι → ℤ) : Fin 3 → ℤ := x ∘ Sum.inl
  let right (x : Fin 3 ⊕ ι → ℤ) : ι → ℤ := x ∘ Sum.inr
  let t := s.image left
  let v := s.image right
  let split (x : Fin 3 ⊕ ι → ℤ) := (left x, right x)
  have hi : Set.InjOn split s := by
    intro x _ y _ he
    funext i
    cases i with
    | inl i => exact congrFun (congrArg Prod.fst he) i
    | inr i => exact congrFun (congrArg Prod.snd he) i
  have hs' : s.image split ⊆ t ×ˢ v := by
    intro i h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx,Finset.mem_image_of_mem _ hx⟩
  let A (i : Fin 3 → ℤ) := sample i (firstThree ξ)
  let B (i : Fin 3 → ℤ) : Option ι → ℝ :=
    fun j => Option.elim j (bary (A i)) (ξ ∘ Sum.inr)
  let Y (k : ι → ℤ) : Option ι → ℤ := fun j => Option.elim j 0 k
  let W (p : (Fin 3 → ℤ) × (ι → ℤ)) := h (A p.1)^2 * f (sample (Y p.2) (B p.1))^2
  have he (x : Fin 3 ⊕ ι → ℤ) : Cubic.insertTriple h f (sample x ξ)^2 = W (split x) := by
    have hev : collapse (sample x ξ) = sample (Y (right x)) (B (left x)) := by
      funext i
      cases i with
      | none =>
        change bary (A (left x)) = ((0 : ℤ) : ℝ) + bary (A (left x))
        simp
      | some => rfl
    rw [Cubic.insertTriple,hev,mul_pow]
    rfl
  have ht : ∀ x ∈ t, x 0 = 0 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    exact hs y hy
  have hY : Set.InjOn Y v :=
    fun _ _ _ _ h => funext fun i => congrFun h (some i)
  simp_rw [he]
  rw [← Finset.sum_image hi]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs' (fun _ _ _ =>
    mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans ?_
  rw [Finset.sum_product, mul_pow]
  calc
    _ ≤ ∑ i ∈ t, (h (A i))^2 * N^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      change (∑ j ∈ v, h (A i)^2 * f (sample (Y j) (B i))^2) ≤ _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hf.samples v Y hY (fun _ _ => rfl) (B i)) (sq_nonneg _)
    _ ≤ M^2 * N^2 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hh.bound t ht (firstThree ξ)) (sq_nonneg _)

end Hubbard.Line.Cubic
