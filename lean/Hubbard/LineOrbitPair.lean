module

public import Hubbard.LineSumEntire
public import Hubbard.LineMomentumMean
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# Covariance of two complex-time local orbits

Stationarity on the real axis fixes the entire continuation of a pair.
This also covers the first slot at non-real time, where the adjoint
conjugates the time parameter.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Hubbard.Line

variable (p : Model) {X Y : Family}

theorem complex_eq_of_real_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f g : ℂ → E} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ t : ℝ, f t = g t) : f = g := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)),
      by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact Complex.ofReal_ne_zero.mpr ht⟩
  exact (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (hg.differentiableOn.analyticOnNhd isOpen_univ) (ht.frequently (.of_forall h))

theorem star_localOrbit (hx : Local X) (z : ℂ) :
    star (localOrbit p hx z) = localOrbit p hx.adjoint (star z) := by
  unfold localOrbit expOrbit
  rw [← ofQuasi_star]
  apply ofQuasi_congr
  have he : -star (Complex.I * z) = Complex.I * star z := by
    simp
  rw [star_act, he]
  exact Eventually.of_forall fun _ => rfl

theorem state_localOrbit (hx : Local X) (z : ℂ) :
    state p (localOrbit p hx z) = state p (ofQuasi hx.quasi) := by
  exact congrFun (complex_eq_of_real_eq ((state p).differentiable.comp (hx.entire_localOrbit p))
    (differentiable_const (state p (ofQuasi hx.quasi)))
    (fun t => by rw [Function.comp_apply, localOrbit_real, state_invariant])) z

theorem chainCov_flow (t : ℝ) (a b : ChainAlg) :
    chainCov p (flow p t a) (flow p t b) = chainCov p a b := by
  rw [chainCov, ← map_mul, state_invariant, state_invariant, state_invariant, chainCov]

theorem chainCov_orbit_shift (hx : Local X) (hy : Local Y) (x : ℤ) (z w : ℂ) :
    chainCov p (localOrbit p hx z) (translate x (localOrbit p hy w)) =
      chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy (w-z))) := by
  let b := translate x (localOrbit p hy w)
  have hd : Differentiable ℂ (fun u => chainCov p (localOrbit p hx u) b) :=
    ((state p).differentiable.comp ((hx.entire_localOrbit p).mul_const b)).sub
      (((state p).differentiable.comp (hx.entire_localOrbit p)).mul_const (state p b))
  have hd' : Differentiable ℂ (fun u =>
      chainCov p (ofQuasi hx.quasi) (translate x (localOrbit p hy (w-u)))) :=
    (shiftedCov p (ofQuasi hx.quasi) x).differentiable.comp
      ((hy.entire_localOrbit p).comp (differentiable_const w |>.sub differentiable_id))
  refine congrFun (complex_eq_of_real_eq hd hd' ?_) z
  intro t
  rw [localOrbit_real, ← chainCov_flow p t (ofQuasi hx.quasi),
    ← translate_flow, flow_localOrbit, add_sub_cancel]

theorem chainCov_star_orbit (hx : Local X) (hy : Local Y) (x : ℤ) (z w : ℂ) :
    chainCov p (star (localOrbit p hx z)) (translate x (localOrbit p hy w)) =
      chainCov p (ofQuasi hx.adjoint.quasi) (translate x (localOrbit p hy (w - star z))) := by
  rw [star_localOrbit, chainCov_orbit_shift]

end Hubbard.Line
