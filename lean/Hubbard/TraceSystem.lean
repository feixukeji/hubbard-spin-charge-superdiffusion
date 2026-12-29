module

public import Hubbard.RingProgram
public import Hubbard.RingCounter
public import Hubbard.TraceLimit
public import Hubbard.TraceContinuous

/-!
# Brownian Taylor coefficients in the auxiliary space

The counter shifts implement multiplication by the spectral parameter.
The drift advances two levels, the three noise matrices advance one.
The solution is the entrywise almost sure limit of the dyadic Euler
scheme with the Itô correction included in the drift.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem
open Line RingSeries TraceBrownian TraceReplica

def driftBlock (ξ : ℝ) : AuxSplit.Mat ℂ :=
  (1/2 : ℂ) • RingLocalGenerator.squares + (ξ:ℂ) • Insertion.e .z

def D (K : ℕ) (scalar : Bool) (ξ : ℝ) : Matrix (Level K) (Level K) ℂ :=
  Matrix.of fun x y =>
    if scalar = false ∧ x.1.val + 2 = y.1.val then driftBlock ξ x.2 y.2 else 0

def coeff (K : ℕ) (scalar : Bool) (ξ : ℝ) (ω : Ω) (q : ℕ) (i j : Fin 2) : ℂ :=
  solution (D K scalar ξ) (noise K scalar) ω (0,i) (readLevel K q j)

def X (q : ℕ) (ξ : ℝ) (ω : Ω) : ℂ := ∑ i, coeff q false ξ ω q i i

def m (ω : Ω) : ℝ := W 2 1 ω

def moment (s : List ℕ) (u : ℕ) (ξ : ℝ) (ω : Ω) :=
  (m ω:ℂ)^u * (s.map fun q => X q ξ ω).prod

end Hubbard.TraceSystem
