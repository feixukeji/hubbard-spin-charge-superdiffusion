module

public import Hubbard.CubicFarSplit
public import Hubbard.CubicContactBound

/-!
# Common norm bounds for the cubic residuals

Each row is tested separately before summing over the position of the
old derivative. The exceptional double contact has already been included
in the bound for the last current.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {p : Model} {R D ℓ d M N L₀ A B C E : ℝ} {m g : ℕ} {L : Fin m → ℝ}
  {G H : OldSites m → Kernel} {I : Fin m → OldSites m → Kernel} {f : Profile m}

def tripleCost (p : Model) :=
  ‖scale p‖ * (2*physicalCost p + 3*physicalCost p + ‖oldScale p‖*(2*physicalCost p))

def pairTermsCost (p : Model) :=
  (‖scale p‖ * ‖(p.U:ℂ)⁻¹‖) *
    (physicalCost p + physicalCost p + ‖oldScale p‖*physicalCost p)

theorem tripleCost_nonneg (p : Model) : 0 ≤ tripleCost p := by
  have := physicalCost_pos p
  unfold tripleCost
  positivity

theorem pairTermsCost_nonneg (p : Model) : 0 ≤ pairTermsCost p := by
  have := physicalCost_pos p
  unfold pairTermsCost
  positivity

theorem three_terms_le (F : LineHilbert p → LineHilbert p) (hF : ∀ v, ‖F v‖ ≤ A*‖v‖)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (x y : LineHilbert p) (z : Fin m → LineHilbert p)
    (hM : 0 ≤ M) (hL : ∀ i, 0 ≤ L i) (hL₀ : ∑ i, L i ≤ L₀)
    (hx : ‖x‖ ≤ B * Real.sqrt N * M) (hy : ‖y‖ ≤ C * Real.sqrt N * M)
    (hz : ∀ i, ‖z i‖ ≤ E * Real.sqrt N * L i) :
    ‖F (x+y) + ∑ i, oldScale p • F (z i)‖ ≤
      A * (B+C+‖oldScale p‖*E) * Real.sqrt N * (M+L₀) := by
  have h₁ : M ≤ M + L₀ := le_add_of_nonneg_right
    ((Finset.sum_nonneg fun i _ => hL i).trans hL₀)
  have h₂ : ∑ i, L i ≤ M + L₀ := hL₀.trans (le_add_of_nonneg_left hM)
  have hxy : ‖F (x+y)‖ ≤ A * ((B+C)*Real.sqrt N * (M+L₀)) := by
    refine (hF _).trans (mul_le_mul_of_nonneg_left
      ((norm_add_le ..).trans ((add_le_add hx hy).trans ?_)) hA)
    rw [← add_mul,← add_mul]
    gcongr
  have hs : ‖∑ i, oldScale p • F (z i)‖ ≤
      ‖oldScale p‖ * (A * (E * Real.sqrt N * (M+L₀))) := by
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun i _ =>
      show ‖oldScale p • F (z i)‖ ≤ ‖oldScale p‖ * (A * (E * Real.sqrt N * L i)) by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left
          ((hF _).trans (mul_le_mul_of_nonneg_left (hz i) hA)) (norm_nonneg _)).trans ?_)
    rw [← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum]
    gcongr
  exact (norm_add_le ..).trans ((add_le_add hxy hs).trans_eq (by ring))

theorem RelativeScale.tripleTerms_bound (h : RelativeScale p R D ℓ d m g)
    (hh : p.h = 0) (hG : TripleBound ℓ d g G N M) (hH : TripleBound ℓ d g H N M)
    (hI : ∀ i, TripleBound ℓ d g (I i) N (L i)) (hL : ∑ i, L i ≤ L₀)
    (b : Axis) (a : Fin m → Axis) :
    ‖tripleTerms hh D ℓ b a G H I‖ ≤ tripleCost p * Real.sqrt N * (M+L₀) := by
  have hp := physicalCost_pos p
  exact three_terms_le (fun x => scale p • x) (fun x => (norm_smul _ x).le)
    (norm_nonneg _) (by positivity) (by positivity) (by positivity)
    _ _ _ hG.nonneg (fun i => (hI i).nonneg) hL
    (h.js_bound hh hG b a none) (h.last_bound hh hH b a none)
    (fun i => h.spin_bound hh (hI i) b a (some i))

theorem RelativeScale.pairTerms_bound (h : RelativeScale p R D ℓ d m g)
    (hh : p.h = 0)
    (hG : PairBound ℓ d g (fun t => bondStep (unpacked gevreyCutoff ℓ f t)) N M)
    (hH : PairBound ℓ d g (fun t => bondLast (unpacked gevreyCutoff ℓ f t)) N M)
    (hI : ∀ i, PairBound ℓ d g (fun t => F (unpacked gevreyCutoff ℓ (oldStep i f) t)) N (L i))
    (hL : ∑ i, L i ≤ L₀) (b : Axis) (a : Fin m → Axis) :
    ‖pairTerms hh D ℓ f b a‖ ≤ pairTermsCost p * Real.sqrt N * (M+L₀) := by
  have hp := physicalCost_pos p
  have hF (x : LineHilbert p) : ‖scale p • (p.U:ℂ)⁻¹ • x‖ ≤
      ‖scale p‖ * ‖(p.U:ℂ)⁻¹‖ * ‖x‖ := by rw [norm_smul,norm_smul,mul_assoc]
  exact three_terms_le (fun x => scale p • (p.U:ℂ)⁻¹ • x) hF
    (by positivity) hp.le hp.le hp.le _ _ _ hG.nonneg (fun i => (hI i).nonneg) hL
    (h.pair_bound hh hG (located_K hh) (located_spin hh .y) b a none)
    (h.pair_bound hh hH (located_current p .z) (located_current p .y) b a none)
    (fun i => h.pair_bound hh (hI i) (located_current p .z) (located_spin hh .y)
      b a (some i))

end Hubbard.Line.Cubic
