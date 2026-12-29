module

public import Hubbard.CubicShapeCost
public import Hubbard.CubicRelativeKernel
public import Hubbard.CubicFarSplit
import Mathlib.Tactic.FinCases

/-!
# Rows of the lattice difference and of the Taylor remainder

All three new sites are held fixed. The same unit step is taken for the
entire row, so the square sum is controlled by the shifted lattice estimate.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {m : ℕ} {f : Profile m} {M d ℓ C ρ : ℝ}

def RowBound (G : OldSites m → Kernel) (M : ℝ) : Prop :=
  ∀ r s (B : Finset (OldSites m)), ∑ t ∈ B, ‖G t 0 r s‖^2 ≤ M^2

theorem slice_freeze (h : Triple → ℝ) (f : Profile m) (t : OldSites m) (x y z : ℤ) :
    slice (freeze (positions x y z) (insertTriple h f)) t 0 =
      (h (positions x y z) : ℂ) * slice f t (center x y z) := by
  rw [slice, freeze, insertTriple, Complex.ofReal_mul]
  rfl

theorem slice_raw (ℓ : ℝ) (f : Profile m) (t : OldSites m) (x y z : ℤ) :
    slice (freeze (positions x y z) (rawProfile ℓ f)) t 0 =
      unpacked gevreyCutoff ℓ f t x y z := by
  rw [rawProfile,slice_freeze,unpacked,kernel,phiTriple_eq]
  rfl

theorem slice_lead (ℓ : ℝ) (hf : ContDiff ℝ ∞ f) (t : OldSites m) (x y z : ℤ) :
    slice (freeze (positions x y z) (partialAt (.inl 0) (rawProfile ℓ f))) t 0 =
      leading ℓ f t x y z := by
  rw [rawProfile,partialAt_insert_inl (phiTriple_smooth ℓ) hf,freeze_add,freeze_smul,
    leading_eq,← slice_freeze,← slice_freeze]
  simp only [slice,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_add,
    Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]

theorem positions_step₀ (x y z : ℤ) :
    stepCoord 0 1 (positions x y z) = positions (x+1) y z := by
  funext i
  fin_cases i <;> simp [stepCoord,positions]

theorem positions_step₁ (x y z : ℤ) :
    stepCoord 1 1 (positions x y z) = positions x (y+1) z := by
  funext i
  fin_cases i <;> simp [stepCoord,positions]

theorem positions_step₂ (x y z : ℤ) :
    stepCoord 2 1 (positions x y z) = positions x y (z+1) := by
  funext i
  fin_cases i <;> simp [stepCoord,positions]

theorem ShapeCost.grid_step (h : ShapeCost C) (hρ : 0 < ρ) (hl : 0 < ℓ) (hd : ℓ ≤ d)
    (hf : CoeffBound none (ρ*d) f M) (i : Fin 3) (w : Triple) :
    GridBound none (freeze (stepCoord i 1 w) (rawProfile ℓ f) -
      freeze w (rawProfile ℓ f)) (firstCost C ρ * M / ℓ) := by
  have hs : ContDiff ℝ ∞ (rawProfile ℓ f) :=
    insertTriple_smooth (phiTriple_smooth ℓ) hf.smooth
  simpa only [abs_one,one_mul] using!
    freeze_difference hs i w 1 (h.first_grid hρ hl hd hf i)

theorem slice_sub (f g : Profile m) (t : OldSites m) (x : ℝ) :
    slice (f-g) t x = slice f t x - slice g t x := by
  simp only [slice,Pi.sub_apply,Complex.ofReal_sub]

theorem ShapeCost.diff_row (h : ShapeCost C) (hρ : 0 < ρ) (hl : 0 < ℓ) (hd : ℓ ≤ d)
    (hf : CoeffBound none (ρ*d) f M) :
    RowBound (fun t => diff (unpacked gevreyCutoff ℓ f t)) (firstCost C ρ * M / ℓ) := by
  intro r s B
  have hb := (h.grid_step hρ hl hd hf 0 (positions 0 r s)).slice B 0
  simpa only [positions_step₀,slice_sub,slice_raw,diff] using hb

theorem ShapeCost.diff_remainder (h : ShapeCost C) (hρ : 0 < ρ)
    (hl : 0 < ℓ) (hd : ℓ ≤ d) (hf : CoeffBound none (ρ*d) f M) :
    RowBound ((fun t => diff (unpacked gevreyCutoff ℓ f t)) - leading ℓ f)
      (secondCost C ρ * M / ℓ^2) := by
  intro r s B
  have hs : ContDiff ℝ ∞ (rawProfile ℓ f) :=
    insertTriple_smooth (phiTriple_smooth ℓ) hf.smooth
  have hb : GridBound none (freeze (stepCoord 0 1 (positions 0 r s)) (rawProfile ℓ f) -
      freeze (positions 0 r s) (rawProfile ℓ f) -
      freeze (positions 0 r s) (partialAt (.inl 0) (rawProfile ℓ f)))
      (secondCost C ρ * M / ℓ^2) :=
    freeze_remainder hs 0 _ (h.second_grid hρ hl hd hf 0)
  have he := hb.slice B 0
  simp only [positions_step₀,slice_sub,slice_raw,slice_lead ℓ hf.smooth] at he
  exact he

theorem GridBound.step_old {i : Fin m} (h : GridBound none (partialAt (some i) f) M)
    (hf : ContDiff ℝ ∞ f) : GridBound none (oldStep i f) M := by
  simpa only [stepCoord,one_smul,abs_one,one_mul] using! h.difference hf 1

theorem GridBound.taylor_old {i : Fin m}
    (h : GridBound none (partialAt (some i) (partialAt (some i) f)) M)
    (hf : ContDiff ℝ ∞ f) :
    GridBound none (oldStep i f - partialAt (some i) f) M := by
  simpa only [stepCoord,one_smul,one_pow,one_mul] using! h.taylor hf 1

end Hubbard.Line.Cubic
