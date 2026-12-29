module

public import Hubbard.CubicPairScale
public import Hubbard.CubicRelativeNear
public import Hubbard.CubicTermBounds
public import Hubbard.CubicFrozenRows

/-!
# Bounds for the two-site terms of an active replacement

Moving the current bond moves both of its endpoints. The difference is
split along this two-step path before taking the square sum over the old
coordinates. The costs of the old derivatives are summed over their
marked positions.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {p : Model} {R C ρ ℓ d M : ℝ} {θ : ℝ → ℝ} {m g : ℕ} {f : Profile m}

theorem slice_add (f g : Profile m) (t : OldSites m) (x : ℝ) :
    slice (f+g) t x = slice f t x + slice g t x := by
  simp only [slice,Pi.add_apply,Complex.ofReal_add]

theorem ShapeCost.bondStep_row (h : ShapeCost C) (hρ : 0 < ρ)
    (hl : 0 < ℓ) (hd : ℓ ≤ d) (hf : CoeffBound none (ρ*d) f M)
    (s : ℤ) (B : Finset (OldSites m)) :
    ∑ t ∈ B, ‖bondStep (unpacked gevreyCutoff ℓ f t) 0 s‖^2 ≤
      (2 * (firstCost C ρ * M / ℓ))^2 := by
  have h₁ := h.grid_step hρ hl hd hf 0 (positions 0 1 s)
  have h₂ := h.grid_step hρ hl hd hf 1 (positions 1 1 s)
  have hb := (h₁.add h₂).slice B 0
  simp only [positions_step₀,positions_step₁,slice_add,slice_sub,slice_raw,zero_add] at hb
  rw [two_mul]
  refine le_trans (le_of_eq ?_) hb
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [bondStep,F,F,zero_add,norm_sub_rev]
  apply congrArg (fun v : ℂ => ‖v‖^2)
  abel

theorem ShapeCost.bondLast_row (h : ShapeCost C) (hρ : 0 < ρ)
    (hl : 0 < ℓ) (hd : ℓ ≤ d) (hf : CoeffBound none (ρ*d) f M)
    (s : ℤ) (B : Finset (OldSites m)) :
    ∑ t ∈ B, ‖bondLast (unpacked gevreyCutoff ℓ f t) 0 s‖^2 ≤
      (2 * (firstCost C ρ * M / ℓ))^2 := by
  have h₁ := h.grid_step hρ hl hd hf 2 (positions 0 1 s)
  have h₂ := h₁.mono (show firstCost C ρ * M / ℓ ≤ 2 * (firstCost C ρ * M / ℓ) by
    linarith [h₁.nonneg])
  simpa only [positions_step₂,slice_sub,slice_raw,bondLast,F,zero_add] using h₂.slice B 0

theorem ShapeCost.bondStep_bound (h : ShapeCost C) (hρ : 0 < ρ)
    (hl : 1 ≤ ℓ) (hd : ℓ ≤ d) (hf : CoeffBound none (ρ*d) f M)
    {δ : ℝ} (hs : Separated g δ f) :
    PairBound ℓ δ g (fun t => bondStep (unpacked gevreyCutoff ℓ f t))
      (10*ℓ) (2 * (firstCost C ρ * M / ℓ)) := by
  have h₀ := zero_lt_one.trans_le hl
  have hc := h.first_pos hρ
  have hm := hf.nonneg
  exact ⟨by positivity,h.bondStep_row hρ h₀ hd hf,
    fun T hT _ => (Nat.cast_le.mpr (Finset.card_le_card hT)).trans (card_window hl),
    hs.bondStep_near h₀⟩

theorem ShapeCost.bondLast_bound (h : ShapeCost C) (hρ : 0 < ρ)
    (hl : 1 ≤ ℓ) (hd : ℓ ≤ d) (hf : CoeffBound none (ρ*d) f M)
    {δ : ℝ} (hs : Separated g δ f) :
    PairBound ℓ δ g (fun t => bondLast (unpacked gevreyCutoff ℓ f t))
      (10*ℓ) (2 * (firstCost C ρ * M / ℓ)) := by
  have h₀ := zero_lt_one.trans_le hl
  have hc := h.first_pos hρ
  have hm := hf.nonneg
  exact ⟨by positivity,h.bondLast_row hρ h₀ hd hf,
    fun T hT _ => (Nat.cast_le.mpr (Finset.card_le_card hT)).trans (card_window hl),
    hs.bondLast_near h₀⟩

theorem Node.pairTerms_bound (x : Node R ρ) (hh : p.h = 0)
    (hr : PhysicalScale p 10 (1/4) R) (hρ : 0 < ρ) (hC : ShapeCost C)
    (hw : 1 ≤ ℓ) (hw' : ℓ ≤ x.d/100) :
    ‖pairTerms hh R ℓ x.f x.b x.a‖ ≤ pairTermsCost p * Real.sqrt (10*ℓ) *
      (2 * (firstCost C ρ * x.M / ℓ) + x.M / (ρ*x.d)) := by
  have hd : ℓ ≤ x.d := by linarith
  obtain ⟨v,hv,hv'⟩ := x.coeff.first
  rw [Fintype.sum_option] at hv'
  have hs : ∑ i, v (some i) ≤ x.M / (ρ*x.d) :=
    (le_add_of_nonneg_left (hv none).nonneg).trans hv'
  exact (x.relativeScale hr hw hw').pairTerms_bound (L := fun i => v (some i)) hh
    (hC.bondStep_bound hρ hw hd x.coeff x.geo.ordered)
    (hC.bondLast_bound hρ hw hd x.coeff x.geo.ordered)
    (fun i => x.geo.ordered.F_bound (.step x.f i) gevreyCutoff_cutoff hw
      ((hv (some i)).step_old x.coeff.smooth)) hs x.b x.a

end Hubbard.Line.Cubic
