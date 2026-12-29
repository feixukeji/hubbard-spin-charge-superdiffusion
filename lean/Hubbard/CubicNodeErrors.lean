module

public import Hubbard.CubicDiscardRows
public import Hubbard.CubicPrimitiveBound
public import Hubbard.CubicFarError

/-!
# Bounds for the three errors in the cubic step

The old derivatives are summed using the coefficient cost of the
incoming node. Counting near collisions precedes Taylor expansion.
Pair contractions are removed from the retained leading part only.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {p : Model} {R ρ C ℓ u : ℝ}

theorem Node.discarded_bound (x : Node R ρ) (hh : p.h = 0)
    (hr : PhysicalScale p 10 (1/4) R) (hρ : 0 < ρ) (hC : ShapeCost C)
    (hw : 1 ≤ ℓ) (hw' : ℓ ≤ x.d/100) (hu : 1 ≤ u) :
    ‖discardedTerms hh R ℓ u x.f x.b x.a‖ ≤
      tripleCost p * Real.sqrt (675*u*ℓ) * (firstCost C ρ * x.M / ℓ + x.M / (ρ*x.d)) := by
  have hℓ := zero_lt_one.trans_le hw
  have hd : ℓ ≤ x.d := by linarith
  have hc := hC.first_pos hρ
  have hm := x.coeff.nonneg
  obtain ⟨L,hL,hs⟩ := x.coeff.first
  rw [Fintype.sum_option] at hs
  have ht : ∑ i, L (some i) ≤ x.M / (ρ*x.d) := by linarith [(hL none).nonneg]
  have h := hC.diff_row hρ hℓ hd x.coeff
  have he := (x.relativeScale hr hw hw').discarded_bound hh x.geo.ordered hu
    (by positivity : 0 ≤ firstCost C ρ * x.M / ℓ)
    (L := fun i => L (some i)) (fun i => (hL (some i)).nonneg)
    h.rawOff h.rawLast
    (fun i => ((hL (some i)).step_old x.coeff.smooth).ordered_row ℓ) x.b x.a
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht)
    (mul_nonneg (tripleCost_nonneg p) (Real.sqrt_nonneg _)))

theorem Node.taylor_bound (x : Node R ρ) (hh : p.h = 0)
    (hr : PhysicalScale p 10 (1/4) R) (hρ : 0 < ρ) (hC : ShapeCost C)
    (hw : 1 ≤ ℓ) (hw' : ℓ ≤ x.d/100) (u : ℝ) :
    ‖taylorError hh R ℓ u x.f x.b x.a‖ ≤
      tripleCost p * (10*ℓ) * (secondCost C ρ * x.M / ℓ^2 + 4*x.M / (ρ*x.d)^2) := by
  have hℓ := zero_lt_one.trans_le hw
  have hd : ℓ ≤ x.d := by linarith
  have hc := hC.second_pos hρ
  have hm := x.coeff.nonneg
  have hn : 0 ≤ secondCost C ρ * x.M / ℓ^2 := by positivity
  obtain ⟨L,hL,hs⟩ := x.coeff.diagonal
  rw [Fintype.sum_option] at hs
  have ht : ∑ i, L (some i) ≤ 4*x.M/(ρ*x.d)^2 := by linarith [(hL none).nonneg]
  have h := hC.diff_remainder hρ hℓ hd x.coeff
  have he := (x.relativeScale hr hw hw').tripleTerms_bound hh
    (L := fun i => L (some i))
    (I := fun i => retain u (rawOld ℓ x.f i - oldLeading ℓ x.f i))
    (retained_remainder hw u hn h.off_remainder (x.geo.ordered.rawOff_near hℓ)
      (x.geo.ordered.newOff_near hℓ))
    (retained_remainder hw u hn h.last_remainder (x.geo.ordered.rawLast_near hℓ)
      (x.geo.ordered.newLast_near hℓ))
    (fun i => retained_remainder hw u (hL (some i)).nonneg
      (((hL (some i)).taylor_old x.coeff.smooth).old_remainder ℓ)
      (x.geo.ordered.rawOld_near hℓ i) (x.geo.ordered.oldLeading_near hℓ i))
    ht x.b x.a
  rw [Real.sqrt_sq (show 0 ≤ 10*ℓ by linarith)] at he
  exact he

theorem Node.restore_bound (x : Node R ρ) (hh : p.h = 0) (hs : FarScale p 1 R)
    (hσ : 1 ≤ ρ*x.d) (hw : 1 ≤ ℓ) (hw' : ℓ ≤ x.d/100)
    (hu : R^(1/4:ℝ) ≤ u) :
    ‖restoreError hh R ℓ u x.f x.b x.a‖ ≤ restoreCost p * R^(-1/8:ℝ) * x.M :=
  hs.restoreError_rpow hh (by linarith [x.depth]) x.scale_pos.le le_rfl hw
    (by linarith [x.geo.bound]) hu hσ x.coeff x.b x.a

end Hubbard.Line.Cubic
