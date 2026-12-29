module

public import Hubbard.LineStateKMS
public import Hubbard.LineEntire
public import Hubbard.KMSBoundary
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Field.Periodic
import Mathlib.Tactic.Ring

/-!
# Imaginary-time identities for any strip-KMS functional

Shifting an entire local orbit by an arbitrary complex time gives another
analytic element. Uniqueness from the lower KMS boundary identifies its
upper boundary. With the other observable equal to one, this yields an
imaginary-periodic entire function bounded in one period, hence constant.
-/

@[expose] public section
noncomputable section

open Filter Topology

namespace Hubbard.Line

variable {p : Model} {φ : ChainAlg →L[ℂ] ℂ} {X : Family}

theorem Local.orbit_strip (hx : Local X) (p : Model) (φ : ChainAlg →L[ℂ] ℂ)
    (y : ChainAlg) (z : ℂ) :
    KMSStrip p.β (fun t => φ (y * flow p t (localOrbit p hx z)))
      (fun t => φ (y * localOrbit p hx (t + p.β * Complex.I + z)))
      (fun w => φ (y * localOrbit p hx (w+z))) := by
  have hd : Differentiable ℂ (fun w => φ (y * localOrbit p hx (w+z))) :=
    φ.differentiable.comp ((differentiable_const y).mul
      ((hx.entire_localOrbit p).comp (differentiable_id.add_const z)))
  refine ⟨hd.continuous.continuousOn, hd.differentiableOn, ?_,
    fun t => by rw [flow_localOrbit], fun t => rfl⟩
  have hc : Continuous (fun s : ℝ => localOrbit p hx (s * Complex.I + z)) :=
    (hx.entire_localOrbit p).continuous.comp ((Complex.continuous_ofReal.mul
      continuous_const).add continuous_const)
  obtain ⟨M, hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := p.β)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨‖φ‖ * (‖y‖ * M), ?_⟩
  intro w hw
  apply (φ.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [← w.re_add_im, add_assoc, ← flow_localOrbit, norm_flow]
  exact hm w.im hw

namespace IsKMS

variable (hφ : IsKMS p φ) (hβ : 0 < p.β)
include hφ hβ

/-- Cyclicity with imaginary shift, on any translate of a local orbit. -/
theorem orbit_identity (hx : Local X) (y : ChainAlg) (z : ℂ) :
    φ (localOrbit p hx z * y) = φ (y * localOrbit p hx (p.β * Complex.I + z)) := by
  obtain ⟨f, hf⟩ := hφ (localOrbit p hx z) y
  simpa only [flow_zero, Complex.ofReal_zero, zero_add] using
    hf.upper_eq_of_lower (hx.orbit_strip p φ y z) hβ (fun _ => rfl) 0

theorem local_identity (hx : Local X) (y : ChainAlg) :
    φ (ofQuasi hx.quasi * y) = φ (y * ofQuasi (hx.act_quasi p (-(p.β : ℂ)))) := by
  have h := hφ.orbit_identity hβ hx y 0
  rw [localOrbit_zero, add_zero, localOrbit, mul_left_comm, Complex.I_mul_I, mul_neg_one] at h
  exact h

/-- The unbounded imaginary conjugations on the two sides are split equally. -/
theorem half_identity (hx : Local X) (y : ChainAlg) :
    φ (ofQuasi (hx.act_quasi p ((p.β : ℂ)/2)) * y) =
      φ (y * ofQuasi (hx.act_quasi p (-((p.β : ℂ)/2)))) := by
  have h := hφ.orbit_identity hβ hx y (-((p.β : ℂ)/2) * Complex.I)
  have he : Complex.I * (-((p.β : ℂ)/2) * Complex.I) = (p.β : ℂ)/2 := by
    rw [mul_left_comm, Complex.I_mul_I, mul_neg_one, neg_neg]
  have he' : Complex.I * ((p.β : ℂ)*Complex.I + -((p.β : ℂ)/2) * Complex.I) =
      -((p.β : ℂ)/2) := by
    rw [mul_add, he, mul_left_comm, Complex.I_mul_I, mul_neg_one]
    ring
  unfold localOrbit at h
  rw [he, he'] at h
  exact h

/-- Invariance under all complex times on a local analytic element. -/
theorem orbit_invariant (hx : Local X) (z : ℂ) :
    φ (localOrbit p hx z) = φ (ofQuasi hx.quasi) := by
  let f (w : ℂ) := φ (localOrbit p hx w)
  have hd : Differentiable ℂ f := φ.differentiable.comp (hx.entire_localOrbit p)
  obtain ⟨M, hm⟩ := (hx.orbit_strip p φ 1 0).bounded
  simp only [one_mul, add_zero] at hm
  have hb : Bornology.IsBounded (Set.range f) := by
    refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := M)).subset ?_
    rintro _ ⟨w, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hper : Function.Periodic (fun s : ℝ => f (w.re + s * Complex.I)) p.β := by
      intro s
      simp only [Complex.ofReal_add, add_mul, ← add_assoc]
      have h := hφ.orbit_identity hβ hx 1 (w.re + s * Complex.I)
      rw [mul_one, one_mul, add_comm ((p.β : ℂ) * Complex.I)] at h
      exact h.symm
    obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico₀ hβ w.im
    rw [w.re_add_im] at he
    rw [he]
    exact hm _ (by simpa [closedStrip] using And.intro hs.1 hs.2.le)
  have h := hd.apply_eq_apply_of_bounded hb z 0
  simpa only [f, localOrbit_zero] using h

theorem half_invariant (hx : Local X) :
    φ (ofQuasi (hx.act_quasi p ((p.β : ℂ)/2))) = φ (ofQuasi hx.quasi) := by
  have h := hφ.orbit_invariant hβ hx (-((p.β : ℂ)/2) * Complex.I)
  rw [localOrbit, mul_left_comm, Complex.I_mul_I, mul_neg_one, neg_neg] at h
  exact h

end IsKMS
end Hubbard.Line

