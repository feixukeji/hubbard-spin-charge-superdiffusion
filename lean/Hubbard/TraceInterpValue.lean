module

public import Hubbard.TraceSeriesNorm
public import Hubbard.TraceInterpolation

/-! # Real spectral interpolation and substitution of finite Taylor sums -/

@[expose] public section
noncomputable section
namespace Hubbard.TraceSystem
open TraceNodes TraceBrownian Finset

def interp (r : ℝ) (N : ℕ) (b : Bool) (ω : Ω) : ℂ :=
  ∑ i, TraceNodes.weight r N i * valueAt b (node r N i) ω

def approxZ (r : ℝ) (N d : ℕ) (b : Bool) (ω : Ω) : ℂ :=
  ∑ i, TraceNodes.weight r N i * «partial» b d (node r N i) ω

def zCurve (r : ℝ) (N d : ℕ) (ω : Ω) (ξ : ℝ) : ℂ :=
  ∑ i, TraceNodes.weight r N i * ∑ j ∈ range (d+1), (node r N i:ℂ)^j * X j ξ ω

def cap (N : ℕ) := 1 + (2 * Real.exp (2*(N:ℝ)))^2
def logDegree (N : ℕ) := ⌈Real.exp (10*(N:ℝ))⌉₊
def taylorDegree (N : ℕ) := ⌈Real.exp (20*(N:ℝ))⌉₊

end Hubbard.TraceSystem
