module

public import Hubbard.OverlapLimit
public import Hubbard.LineShibaCurrent

/-! # The two longitudinal cutoff observables and their finite Gibbs products -/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Overlap

def spinSide (p : Model) : Channel → Model
  | .spin => p
  | .charge => p.shiba

def testFor (p : Model) (q : Channel) (θ : ℝ → ℝ) (R : ℝ) : Family :=
  let X := test (spinSide p q) (weights θ R) ⌈R⌉₊
  match q with
  | .spin => X
  | .charge => fun n => Shiba.onBox n (X n)

def products (p : Model) (q : Channel) (θ : ℝ → ℝ) (R : ℝ) (x : ℤ) (n : ℕ) : ℂ × ℝ :=
  let Y := testFor p q θ R
  let J := currentAt q (-x)
  (finite p (J * Y) n, (boxDuhamel p Y J 0 n).re)

end Hubbard.Line.Overlap
