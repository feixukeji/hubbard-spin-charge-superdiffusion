module

public import Hubbard.CubicAverageEstimate
public import Hubbard.CubicOrderedBound

/-!
# Discrete Gevrey bound for the averaged cubic coefficients

A single constant works simultaneously for both channels, all six orders,
all shifted lattices and every derivative string.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

theorem avgKernel_bound :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (lead : Bool) (σ : TripleOrder) (K : ℕ) (ε d a₀ : ℝ) (n : ℕ),
      0 < K → 0 < ε → 0 < d → 1 ≤ a₀ →
      ∀ (w : List (Fin 3)) (s : Finset (Fin 3 → ℤ)), (∀ x ∈ s, x 0 = 0) → ∀ ξ : Triple,
      (∑ x ∈ s, (jet w (avgKernel lead σ K ε d a₀ n) (fun i => (x i:ℝ) + ξ i))^2) ≤
        (C^(w.length+1) * (w.length.factorial:ℝ)^2 *
          (childScale K ε d n)⁻¹ ^ w.length * weightedRatio 0 ^ n *
          (if lead then (Real.sqrt K)⁻¹ else ε*d))^2 := by
  obtain ⟨C,hC,h⟩ := orderedKernel_bound
  exact ⟨12*C,by linarith,avgKernel_estimate hC (fun lead σ ℓ n hℓ w x => h lead σ ℓ n w x hℓ)⟩

end Hubbard.Line.Cubic
