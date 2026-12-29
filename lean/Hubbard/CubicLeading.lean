module

public import Hubbard.CubicTransversal
public import Hubbard.CubicOrderedKernel
public import Hubbard.CubicTaylor
public import Hubbard.CubicProductRule

/-!
# Unscaled leading profiles at the new and old derivative sites

The local axis and the normalization of the surrounding spins are kept
outside these scalar arrays.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m : ℕ}

def positions (x y z : ℤ) : Triple := ![(x:ℝ), (y:ℝ), (z:ℝ)]

def leading (ℓ : ℝ) (f : Profile m) (t : OldSites m) : Kernel :=
  fun x y z =>
    (partialAt 0 (phiTriple ℓ) (positions x y z) : ℂ) * slice f t (center x y z) +
      (1/3:ℂ) * unpacked gevreyCutoff ℓ (partialAt none f) t x y z

def offWeight (G : Kernel) : Kernel :=
  fun x y z => if y = x ∨ y = x+1 then 0 else sign x y * G x y z

def lastWeight (G : Kernel) : Kernel :=
  fun x y z => if y < z then G x y z else 0

def newOff (ℓ : ℝ) (f : Profile m) (t : OldSites m) := offWeight (leading ℓ f t)

def newLast (ℓ : ℝ) (f : Profile m) (t : OldSites m) := lastWeight (leading ℓ f t)

def oldLeading (ℓ : ℝ) (f : Profile m) (i : Fin m) (t : OldSites m) :=
  ordered (unpacked gevreyCutoff ℓ (partialAt (some i) f) t)

theorem leading_eq (ℓ : ℝ) (f : Profile m) (t : OldSites m) (x y z : ℤ) :
    leading ℓ f t x y z =
      (partialAt 0 (phiTriple ℓ) (positions x y z) : ℂ) * slice f t (center x y z) +
      (1/3:ℂ) * ((phiTriple ℓ (positions x y z) : ℂ) *
        slice (partialAt none f) t (center x y z)) := by
  rw [leading,unpacked,kernel,phiTriple_eq]
  rfl

end Hubbard.Line.Cubic
