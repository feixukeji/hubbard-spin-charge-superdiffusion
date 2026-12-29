module

public import Hubbard.CubicOneWidth
public import Hubbard.CubicScaleParameters

/-!
# From the restored leading terms to the averaged child profiles

The cutoff for the last layer depends on the width. We apply the exact
one-width identity first and then collect terms with a common layer,
order and branch before forming a single physical word.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {K m g : ℕ} {ε R ρ d D a₀ : ℝ} {f : Profile m}

theorem restoredLeading_average (p : Model) (b : Axis) (a : Fin m → Axis)
    (hg : g ≤ m) (hf : Separated g (max d a₀) f) (hd : 0 < d)
    (ha : 2 ≤ a₀) (hmin : a₀ ≤ fraction K ε*d) (hε : 0 < ε) (he : ε ≤ 1/100)
    (hs : SpanBound (D-d) f) (hi : Stationary f) (hsmooth : ContDiff ℝ ∞ f) :
    (K:ℂ)⁻¹ • (∑ j ∈ Finset.range K, restoredLeading p D (width K ε d j)
      (retainedScale a₀ (width K ε d j)) f b a) =
    ∑ n ∈ Finset.range (lastIndex a₀ (ε*d)+1), ∑ σ : TripleOrder, ∑ e : Branch m,
      physicalWord p D (e.weight p σ • childProfile hg σ e.current e.lead K ε d a₀ n (e.source f))
        (e.axes b a e.current) (childAxes (childEquiv hg σ e.current) (e.axes b a)) := by
  refine Eq.trans ?_ (physicalWord_layer_average p b a hg f D (by linarith : 0<a₀) hmin hε hd)
  refine congrArg ((K:ℂ)⁻¹ • ·) (Finset.sum_congr rfl fun j hj => ?_)
  have hℓ := width_pos K hε hd j
  have hsmall := (width_upper hε.le hd.le (Finset.mem_range.mp hj)).trans
    (by linarith [mul_le_mul_of_nonneg_right he hd.le] : ε*d ≤ d/100)
  have hn := (retainedScale_bounds (by linarith : 0<a₀)
    (hmin.trans (width_lower K hε.le hd.le j))).1
  exact restored_one_width (N := lastIndex a₀ (width K ε d j)) p b a hg hf hd hℓ hsmall ha hn
    hs hi hsmooth

theorem ActiveScale.restoredLeading_average (hr : ActiveScale K ε R ρ)
    (p : Model) (x : Node R ρ) (hact : R^(1/2:ℝ) < x.d) :
    (K:ℂ)⁻¹ • (∑ j ∈ Finset.range K, restoredLeading p R (width K ε x.d j)
      (retainedScale (R^(1/4:ℝ)) (width K ε x.d j)) x.f x.b x.a) =
    ∑ n ∈ Finset.range (lastIndex (R^(1/4:ℝ)) (ε*x.d)+1),
      ∑ σ : TripleOrder, ∑ e : Branch x.m,
      physicalWord p R (e.weight p σ • childProfile x.geo.slot σ e.current e.lead K ε x.d
        (R^(1/4:ℝ)) n (e.source x.f)) (e.axes x.b x.a e.current)
        (childAxes (childEquiv x.geo.slot σ e.current) (e.axes x.b x.a)) :=
  Cubic.restoredLeading_average p x.b x.a x.geo.slot x.geo.ordered x.geo.pos hr.threshold
    (hr.minimum x hact) hr.positive hr.small x.geo.span x.geo.stationary x.coeff.smooth

end Hubbard.Line.Cubic
