module

public import Hubbard.CubicSortSum

/-!
# Averaging physical words before taking the norm

The denominator counts every candidate width. Inactive layers contribute
zero. For each order and each branch the spatial reindexing is independent
of the width, so the finite average is the physical word of the averaged
profile with the same axes and the same marked site.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m g : ℕ}

theorem physicalWord_smul (p : Model) (D c : ℝ) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) :
    physicalWord p D (c • f) b a = (c:ℂ) • physicalWord p D f b a := by
  simp only [physicalWord,slice,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,
    Finset.smul_sum,mul_smul]

theorem physicalWord_sum {ι : Type*} (p : Model) (D : ℝ) (s : Finset ι)
    (f : ι → Profile m) (b : Axis) (a : Fin m → Axis) :
    physicalWord p D (∑ i ∈ s, f i) b a = ∑ i ∈ s, physicalWord p D (f i) b a := by
  simp only [physicalWord,slice,Finset.sum_apply,Complex.ofReal_sum,Finset.sum_smul]
  rw [Finset.sum_comm]

theorem childProfile_average (q : InsertSites m) (hg : g ≤ m) (σ : TripleOrder)
    (lead : Bool) (K : ℕ) (ε d a₀ c : ℝ) (n : ℕ) (f : Profile m) :
    c • childProfile hg σ q lead K ε d a₀ n f =
      (K:ℝ)⁻¹ • ∑ j ∈ activeWidths K ε d a₀ n,
        c • rename (childEquiv hg σ q) (insertTriple (orderedKernel lead σ (width K ε d j) n) f) := by
  funext x
  simp only [Pi.smul_apply,smul_eq_mul,childProfile,rename,insertTriple,
    avgKernel,Finset.sum_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem physicalWord_average (p : Model) (A : InsertSites m → Axis) (q : InsertSites m)
    (hg : g ≤ m) (σ : TripleOrder) (lead : Bool) (K : ℕ) (ε d a₀ D c : ℝ) (n : ℕ)
    (f : Profile m) :
    (K:ℂ)⁻¹ • (∑ j ∈ activeWidths K ε d a₀ n, physicalWord p D
      (c • rename (childEquiv hg σ q) (insertTriple (orderedKernel lead σ (width K ε d j) n) f))
      (A q) (childAxes (childEquiv hg σ q) A)) =
    physicalWord p D (c • childProfile hg σ q lead K ε d a₀ n f)
      (A q) (childAxes (childEquiv hg σ q) A) := by
  rw [childProfile_average,physicalWord_smul p D (K:ℝ)⁻¹,physicalWord_sum,
    Complex.ofReal_inv,Complex.ofReal_natCast]

end Hubbard.Line.Cubic
