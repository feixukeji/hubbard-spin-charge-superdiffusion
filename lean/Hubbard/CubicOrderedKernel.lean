module

public import Hubbard.CubicJet
public import Hubbard.CubicLayers
public import Hubbard.GevreyCutoff

/-!
# The actual ordered three-coordinate kernels in the replacement step

The leading coefficient is the derivative in the first position, so
the minus signs and the reciprocal scale are included. The order
restriction is imposed after multiplying by the collision cutoff.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

abbrev Triple := Fin 3 → ℝ
abbrev TripleOrder := Equiv.Perm (Fin 3)

def coordCut (ℓ : ℝ) (i j : Fin 3) (x : Triple) :=
  gevreyCutoff ((x j - x i)/ℓ)

def phiTriple (ℓ : ℝ) : Triple → ℝ :=
  coordCut ℓ 0 1 * coordCut ℓ 0 2 * coordCut ℓ 1 2

theorem phiTriple_eq (ℓ : ℝ) (x : Triple) :
    phiTriple ℓ x = phi gevreyCutoff ((x 1-x 0)/ℓ) ((x 2-x 0)/ℓ) := by
  simp only [phiTriple,coordCut,Pi.mul_apply,phi,← sub_div,sub_sub_sub_cancel_right]

def layerTriple (ℓ : ℝ) (n : ℕ) (x : Triple) :=
  layer gevreyCutoff ℓ n (x 0) (x 1) (x 2)

def leadingFactor (lead : Bool) (ℓ : ℝ) : Triple → ℝ :=
  if lead then partialAt 0 (phiTriple ℓ) else phiTriple ℓ

def fullKernel (lead : Bool) (ℓ : ℝ) (n : ℕ) : Triple → ℝ :=
  leadingFactor lead ℓ * layerTriple ℓ n

def orderedKernel (lead : Bool) (σ : TripleOrder) (ℓ : ℝ) (n : ℕ) (x : Triple) : ℝ :=
  if x (σ 0) < x (σ 1) ∧ x (σ 1) < x (σ 2) then fullKernel lead ℓ n x else 0

end Hubbard.Line.Cubic
