module

public import Hubbard.CubicWordSum
public import Hubbard.CubicGrid
public import Mathlib.Data.Fintype.Pi

/-!
# Finite representatives for all old-spin configurations

The cutoff selecting the barycentre is independent of every old spin.
This gives a common finite window, including all the neighbours needed for
summation by parts. The coefficient itself only needs a bound on its span.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

abbrev Profile (m : ℕ) := (Option (Fin m) → ℝ) → ℝ

variable {m : ℕ} {f : Profile m} {θ : ℝ → ℝ} {D ℓ : ℝ}

def row (y : OldSites m) (z : ℝ) (i : Option (Fin m)) :=
  i.elim z (fun j => (y j : ℝ))

def slice (f : Profile m) (y : OldSites m) (z : ℝ) : ℂ := f (row y z)

def shifted (y : OldSites m) (x : ℤ) : OldSites m := fun i => y i + x

theorem Stationary.slice (hf : Stationary f) (y : OldSites m) (x : ℤ) (z : ℝ) :
    Cubic.slice f (shifted y x) ((x:ℝ)+z) = Cubic.slice f y z := by
  have h : row (shifted y x) ((x:ℝ)+z) = fun i => row y z i + x := by
    funext i
    cases i <;> simp [row,shifted,add_comm]
  rw [Cubic.slice,Cubic.slice,h,hf]

def oldStep (i : Fin m) (f : Profile m) : Profile m :=
  fun x => f (x + Pi.single (some i) 1) - f x

theorem Stationary.oldStep (hf : Stationary f) (i : Fin m) :
    Stationary (Cubic.oldStep i f) := by
  intro x t
  have h : (fun j => x j + t) + Pi.single (some i) 1 =
      fun j => x j + (Pi.single (some i) 1 : Option (Fin m) → ℝ) j + t := by
    funext j
    simp only [Pi.add_apply]
    ring
  unfold Cubic.oldStep
  rw [h]
  exact congrArg₂ (· - ·) (hf (x + Pi.single (some i) 1) t) (hf x t)

theorem slice_step (f : Profile m) (i : Fin m) (y : OldSites m) (z : ℝ) :
    slice (oldStep i f) y z = slice f (move y i 1) z - slice f y z := by
  have he : row y z + Pi.single (some i) 1 = row (move y i 1) z := by
    funext j
    cases j with
    | none => simp [row]
    | some j => by_cases h : i = j <;> simp [row,move,h,Ne.symm]
  simp only [slice,oldStep,he,Complex.ofReal_sub]

def anchored (f : Profile m) (y : OldSites m) (z : ℝ) := anchor z * slice f y z

def packed (θ : ℝ → ℝ) (ℓ : ℝ) (f : Profile m) (y : OldSites m) :=
  kernel θ ℓ (anchored f y)

theorem packed_step (θ : ℝ → ℝ) (ℓ : ℝ) (f : Profile m) (i : Fin m) :
    oldForward (packed θ ℓ f) i = packed θ ℓ (oldStep i f) := by
  funext y j k z
  simp only [oldForward,packed,kernel,Pi.sub_apply,anchored,slice_step,mul_sub]

theorem packed_covers (hθ : Cutoff θ) (hℓ : 0 < ℓ) (f : Profile m) (y : OldSites m) :
    Covers (window 1 ℓ) (packed θ ℓ f y) :=
  kernel_covers hθ hℓ (fun z hz => anchor_support z (left_ne_zero_of_mul hz))

def box (m : ℕ) (D : ℝ) : Finset (OldSites m) :=
  Fintype.piFinset fun _ : Fin m => Finset.Icc (-⌈D⌉) ⌈D⌉

theorem mem_box {y : OldSites m} (hy : ∀ i, |(y i:ℝ)| ≤ D) : y ∈ box m D := by
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
  have h := abs_le.mp ((hy i).trans (Int.le_ceil D))
  exact_mod_cast h

theorem SpanBound.slice (hf : SpanBound D f) {y : OldSites m} {z : ℝ}
    (hy : Cubic.slice f y z ≠ 0) (i : Fin m) : |(y i:ℝ)-z| ≤ D :=
  hf (row y z) (fun he => hy (by simp [Cubic.slice,he])) (some i) none

theorem packed_old (hf : SpanBound D f) (θ : ℝ → ℝ) (ℓ : ℝ) :
    CoversOld (box m (D+2)) (packed θ ℓ f) := by
  intro y hy
  obtain ⟨i,j,k,h⟩ : ∃ i j k, packed θ ℓ f y i j k ≠ 0 := by
    by_contra! hn
    exact hy (funext fun i => funext fun j => funext fun k => hn i j k)
  have he : anchored f y (center i j k) ≠ 0 := right_ne_zero_of_mul h
  have hz := anchor_support _ (left_ne_zero_of_mul he)
  have hb (l : Fin m) := abs_le.mp (hf.slice (right_ne_zero_of_mul he) l)
  rw [abs_le] at hz
  constructor
  · apply mem_box
    intro l
    rw [abs_le]
    constructor <;> linarith [hb l]
  · intro l
    apply mem_box
    intro u
    rw [abs_le,move]
    split <;> push_cast <;> constructor <;> linarith [hb u]

theorem packed_derives {p : Model} (hh : p.h = 0) (hu : p.U ≠ 0)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) (hf : SpanBound D f)
    (b : Axis) (a : Fin m → Axis) :
    Derives p (indexedPrimitive p (window 1 ℓ) (box m (D+2)) (packed θ ℓ f) b a)
      (indexedPair p (window 1 ℓ) (box m (D+2)) (packed θ ℓ f) b a +
        indexedResidual p (window 1 ℓ) (box m (D+2)) (packed θ ℓ f) b a +
        indexedOld p (window 1 ℓ) (box m (D+2)) (packed θ ℓ f) b a) :=
  indexed_derives hh hu (packed_old hf θ ℓ) (packed_covers hθ hℓ f)
    (fun y => kernel_symmetric hθ ℓ (anchored f y)) b a

end Hubbard.Line.Cubic
