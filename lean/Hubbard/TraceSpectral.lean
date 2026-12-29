module

public import Hubbard.TraceSystem
public import Hubbard.TraceCounterNorm

/-! # Direct evaluation of the spectral parameter on the Brownian mesh -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace Hubbard.TraceSystem
open TraceBrownian TraceReplica Line

def axis (a : Fin 3) : Axis := if a = 0 then .x else if a = 1 then .y else .z
def spectralD (z : ℂ) (ξ : ℝ) := z^2 • driftBlock ξ
def spectralV (z : ℂ) (a : Fin 3) := z • Insertion.e (axis a)
def mesh (N : ℕ) (z : ℂ) (ξ : ℝ) := E (spectralD z ξ) (spectralV z) N
def G (z : ℂ) (ξ : ℝ) := solution (spectralD z ξ) (spectralV z)
def tr (z : ℂ) (ξ : ℝ) (ω : Ω) := Matrix.trace (G z ξ ω)
def meshTrace (N : ℕ) (z : ℂ) (ξ : ℝ) (ω : Ω) := Matrix.trace (mesh N z ξ ω)
def meshCoeff (N q : ℕ) (ξ : ℝ) (ω : Ω) :=
  ∑ i : Fin 2, E (D q false ξ) (RingSeries.noise q false) N ω (0,i)
    (RingSeries.readLevel q q i)

def series (z : ℂ) (ξ : ℝ) (ω : Ω) := ∑' q : ℕ, z^q * X q ξ ω
def Xd (q : ℕ) (ω : Ω) := deriv (fun ξ => X q ξ ω) 0
def seriesDerivative (z : ℂ) (ω : Ω) := ∑' q : ℕ, z^q * Xd q ω

end Hubbard.TraceSystem
