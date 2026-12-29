module

public import Hubbard.CubicBranch
public import Hubbard.CubicKernelMass
public import Hubbard.CubicDerivativeCost
public import Hubbard.CubicNode
public import Hubbard.CubicSortWord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Summing the Gevrey masses of the physical branches

Each old derivative is charged to its own entry of the derivative
majorant. Summing these entries before the next iteration makes the
gain independent of the number of old spins.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m K : ℕ} {C ρ R d ε M : ℝ} {p : Model} {D : Option (Fin m) → ℝ}
  {f : Profile m}

def Branch.sourceMass (e : Branch m) (M : ℝ) (D : Option (Fin m) → ℝ) : ℝ :=
  match e with
  | .inl (_,lead,_) => if lead then M else D none
  | .inr (i,_) => D (some i)

def Branch.reduced (e : Branch m) (K : ℕ) (ε d M : ℝ) (D : Option (Fin m) → ℝ) : ℝ :=
  (if e.lead then (Real.sqrt K)⁻¹ else ε*d) * e.sourceMass M D

theorem Branch.total (K : ℕ) (ε d M : ℝ) (D : Option (Fin m) → ℝ) :
    ∑ e : Branch m, e.reduced K ε d M D =
      4 * (Real.sqrt K)⁻¹ * M + ε*d*(4*D none + 2*∑ i, D (some i)) := by
  simp only [Branch,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    reduced,lead,sourceMass,ite_true,Bool.false_eq_true,ite_false,Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

theorem Branch.total_le (K : ℕ) (hε : 0 < ε) (hd : 0 < d) (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hD : ∀ i, 0 ≤ D i) (hs : ∑ i, D i ≤ 4/(ρ*d)*M) :
    ∑ e : Branch m, e.reduced K ε d M D ≤
      (4+16/ρ) * ((Real.sqrt K)⁻¹+ε) * M := by
  have ha : 0 ≤ ∑ i, D (some i) := Finset.sum_nonneg fun _ _ => hD _
  have hb : 4*D none + 2*∑ i, D (some i) ≤ 4*(4/(ρ*d)*M) := by
    rw [Fintype.sum_option] at hs
    linarith
  rw [total]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (mul_pos hε hd).le)).trans ?_
  have he : ε*d*(4*(4/(ρ*d)*M)) = 16/ρ*ε*M := by field_simp; ring
  rw [he]
  have h₁ : 0 ≤ 4*ε*M := by positivity
  have h₂ : 0 ≤ 16/ρ * (Real.sqrt K)⁻¹ * M := by positivity
  linarith

theorem Branch.geometry {g : ℕ} {a₀ : ℝ} (e : Branch m) (hf : Geometry R a₀ d g f) :
    Geometry R a₀ d g (e.source f) := by
  rcases e with ⟨l,b,n⟩ | ⟨i,n⟩
  · cases b
    · exact hf.partialAt none
    · exact hf
  · exact hf.partialAt (some i)

theorem Branch.source_bound (e : Branch m) (hd : 0 < d) (hρ : 0 < ρ)
    (hf : CoeffBound none (ρ*d) f M)
    (hD : ∀ i, CoeffBound none (ρ*d/2) (partialAt i f) (D i)) :
    CoeffBound none (ρ*d/2) (e.source f) (e.sourceMass M D) := by
  rcases e with ⟨l,b,n⟩ | ⟨i,n⟩
  · cases b
    · exact hD none
    · exact hf.shrink (by positivity) (half_le_self (by positivity))
  · exact hD (some i)

def gainCost (p : Model) (C ρ : ℝ) :=
  (Fintype.card TripleOrder:ℝ) * (branchCost p * C) * (4+16/ρ)

theorem gainCost_pos (p : Model) (h : KernelMass ρ C) : 0 < gainCost p C ρ := by
  have hρ := h.1
  have hC := h.2.1
  have hp := branchCost_pos p
  have hT : 0 < Fintype.card TripleOrder := Fintype.card_pos
  unfold gainCost
  positivity

def Branch.price (e : Branch m) (p : Model) (C : ℝ) (K : ℕ) (ε d M : ℝ)
    (D : Option (Fin m) → ℝ) (n : ℕ) :=
  branchCost p * (C * decay n) * e.reduced K ε d M D

theorem Branch.price_sum (p : Model) (h : KernelMass ρ C) (K : ℕ) (hε : 0 < ε)
    (hd : 0 < d) (hM : 0 ≤ M) (hD : ∀ i, 0 ≤ D i) (hs : ∑ i, D i ≤ 4/(ρ*d)*M)
    (n : ℕ) :
    (∑ _σ : TripleOrder, ∑ e : Branch m, e.price p C K ε d M D n) ≤
      multiplier (gainCost p C ρ) K ε * decay n * M := by
  have hc := mul_pos (branchCost_pos p) (mul_pos h.2.1 (decay_pos n))
  simp only [price,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (total_le K hε hd h.1 hM hD hs) (Nat.cast_nonneg _)) hc.le).trans_eq ?_
  unfold multiplier gainCost
  ring

end Hubbard.Line.Cubic
