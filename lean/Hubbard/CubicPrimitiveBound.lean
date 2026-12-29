module

public import Hubbard.CubicRelativeKernel
public import Hubbard.CubicNode
public import Hubbard.CubicPairBound

/-!
# A linear width bound for the physical primitive

The primitive has a three-site term and an endpoint term. The same
estimate applies to an old derivative profile with a current mark in
the old word.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {p : Model} {R D ℓ d M ρ : ℝ} {m g : ℕ}
  {f F' : Profile m} {θ : ℝ → ℝ}

def primitiveCost (p : Model) :=
  ‖scale p‖ * (2 + ‖(p.U:ℂ)⁻¹‖) * physicalCost p * 10

theorem primitiveCost_nonneg (p : Model) : 0 ≤ primitiveCost p := by
  have := physicalCost_pos p
  unfold primitiveCost
  positivity

theorem RelativeScale.primitive_bound_of_support (h : RelativeScale p R D ℓ d m g)
    (hh : p.h = 0) (hθ : Cutoff θ) (hd : Separated g d f) (hs : SliceSupport f F')
    (hf : GridBound none F' M) (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relPrimitive hh θ D ℓ F' b a q‖ ≤ primitiveCost p * ℓ * M := by
  have h₁ := h.spin_bound hh (hd.ordered_bound hs hθ h.width hf) b a q
  have h₂ := h.pair_bound hh (hd.F_bound hs hθ h.width hf)
    (located_current p .z) (located_spin hh .y) b a q
  have hm := hf.nonneg
  have hc := physicalCost_pos p
  have hw : 1 ≤ 10*ℓ := by linarith [h.width]
  have he : Real.sqrt (10*ℓ) ≤ 10*ℓ :=
    Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩
  rw [Real.sqrt_sq (by linarith : 0 ≤ 10*ℓ)] at h₁
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hc.le) hm)
  rw [relPrimitive,norm_smul]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add h₁ ((norm_smul _ _).le.trans
      (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))))) (norm_nonneg _)).trans_eq ?_
  unfold primitiveCost
  ring

theorem RelativeScale.primitive_bound (h : RelativeScale p R D ℓ d m g)
    (hh : p.h = 0) (hθ : Cutoff θ) (hd : Separated g d f)
    (hf : GridBound none f M) (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    ‖relPrimitive hh θ D ℓ f b a q‖ ≤ primitiveCost p * ℓ * M :=
  h.primitive_bound_of_support hh hθ hd (.self _) hf b a q

theorem Node.relativeScale (x : Node R ρ) (hr : PhysicalScale p 10 (1/4) R)
    (hw : 1 ≤ ℓ) (hw' : ℓ ≤ x.d/100) :
    RelativeScale p R R ℓ (max x.d (R^(1/4:ℝ))) x.m x.g where
  many := hr
  depth := x.depth
  slot := x.geo.slot
  width := hw
  nonneg := x.scale_pos.le
  size := by linarith [x.geo.bound]
  gap := by linarith [le_max_left x.d (R^(1/4:ℝ)),le_max_right x.d (R^(1/4:ℝ))]

theorem Node.primitive_bound (x : Node R ρ) (hh : p.h = 0)
    (hr : PhysicalScale p 10 (1/4) R) (hθ : Cutoff θ)
    (hw : 1 ≤ ℓ) (hw' : ℓ ≤ x.d/100) :
    ‖relPrimitive hh θ R ℓ x.f x.b x.a none‖ ≤ primitiveCost p * x.d * x.M :=
  ((x.relativeScale hr hw hw').primitive_bound hh hθ x.geo.ordered x.coeff.grid
    x.b x.a none).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : ℓ ≤ x.d) (primitiveCost_nonneg p))
      x.coeff.nonneg)

theorem RelativeScale.pairError_bound (h : RelativeScale p R D ℓ d m g)
    {σ : ℝ} {n : ℕ} (hf : CoeffBound none σ f M) (hs : SpanBound D f)
    (hd : Separated g d f) (hθ : Cutoff θ) (hn : (n:ℝ)+1 ≤ ℓ)
    (b : Axis) (a : Fin m → Axis) :
    ‖pairError p θ D ℓ f b a‖ ≤ pairCost p σ n * M :=
  h.many.pairError_bound h.depth h.slot hf hs hd hθ hn (by linarith [h.size])
    (by linarith [h.gap]) b a

end Hubbard.Line.Cubic
