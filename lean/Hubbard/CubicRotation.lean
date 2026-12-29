module

public import Hubbard.CubicRecovery
public import Hubbard.LineRotationCovariant

/-!
# Cubic replacement in every current direction

An exact automorphism rotates the three new factors. It leaves the old
word untouched, so the reduction works for any prescribed old axes.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open CARTrace

variable {p : Model} {X DX : ChainAlg} {s : Finset ℤ} {G : Kernel}

def orient (a : Axis) : ChainAlg ≃⋆ₐ[ℂ] ChainAlg :=
  match a with
  | .x => StarAlgEquiv.refl ℂ ChainAlg
  | .y => spinRotation Rotation.phaseRot
  | .z => spinRotation Rotation.swapRot

theorem orient_current (a : Axis) (x : ℤ) : orient a (currentAxis .x x) = currentAxis a x := by
  cases a
  · rfl
  · exact (covariant_currentAxis x).px
  · exact (covariant_currentAxis x).sx

theorem orient_spin (a : Axis) (x : ℤ) : orient a (spinAxis .x x) = spinAxis a x := by
  cases a
  · rfl
  · exact (covariant_spinAxis x).px
  · exact (covariant_spinAxis x).sx

theorem rotation_alg (U : Rotation.Group) {S : Set ℤ} (h : X ∈ alg annihilate S) :
    spinRotation U X ∈ alg annihilate S := by
  unfold alg at h
  induction h using StarAlgebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, hi, a, rfl⟩ := hx
    rw [spinRotation_annihilate,Rotation.rotate,Rotation.spin_sum]
    exact add_mem ((alg _ _).smul_mem (CARTrace.gen_mem hi _) _)
      ((alg _ _).smul_mem (CARTrace.gen_mem hi _) _)
  | algebraMap z =>
    rw [AlgHomClass.commutes]
    exact (alg annihilate S).algebraMap_mem z
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
  | star _ _ ha => rw [map_star]; exact star_mem ha

theorem orient_alg (a : Axis) {S : Set ℤ} (h : X ∈ alg annihilate S) :
    orient a X ∈ alg annihilate S := by
  cases a
  · exact h
  · exact rotation_alg _ h
  · exact rotation_alg _ h

theorem orient_state (hh : p.h = 0) (a : Axis) (X : ChainAlg) :
    state p (orient a X) = state p X := by
  cases a
  · rfl
  · exact state_spinRotation p hh _ X
  · exact state_spinRotation p hh _ X

theorem orient_flow (hh : p.h = 0) (a : Axis) (t : ℝ) (X : ChainAlg) :
    orient a (flow p t X) = flow p t (orient a X) := by
  cases a
  · rfl
  · exact spinRotation_flow p hh _ t X
  · exact spinRotation_flow p hh _ t X

theorem orient_translate (a : Axis) (x : ℤ) (X : ChainAlg) :
    orient a (translate x X) = translate x (orient a X) := by
  cases a
  · rfl
  · exact spinRotation_translate _ x X
  · exact spinRotation_translate _ x X

def orientCLM (a : Axis) : ChainAlg →L[ℂ] ChainAlg where
  toFun := orient a
  map_add' := map_add _
  map_smul' := map_smul _
  cont := (StarAlgEquiv.isometry _).continuous

theorem Derives.rotated (h : Derives p X DX) (hh : p.h = 0) (a : Axis) :
    Derives p (orient a X) (orient a DX) := by
  refine ⟨orient_alg a h.mem,?_⟩
  have hd := ((orientCLM a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0:ℝ) h.deriv
  change HasDerivAt (fun t => orient a (flow p t X)) (orient a DX) 0 at hd
  simpa only [orient_flow hh] using hd

theorem orient_pair (hh : p.h = 0) (a : Axis) (k : ℝ) (X Y : ChainAlg) :
    momentumPair p k (orient a X) (orient a Y) = momentumPair p k X Y := by
  simp only [momentumPair,pairAt,chainCov,← map_star (orient a),← orient_translate,
    ← map_mul (orient a),orient_state hh]

theorem orient_norm (hh : p.h = 0) (a : Axis) (k : ℝ)
    (hx : X ∈ lineSpan p) (ha : orient a X ∈ lineSpan p) :
    ‖vector p k ha‖ = ‖vector p k hx‖ := by
  have he : ‖vector p k ha‖^2 = ‖vector p k hx‖^2 := by
    rw [norm_sq_vector,norm_sq_vector,orient_pair hh]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt he

def axisRecovered (p : Model) (s : Finset ℤ) (G : Kernel) (a : Axis) :=
  scale p • ∑ x ∈ s, pair s G (densityPair p .spin) x • currentAxis a x

theorem orient_recovered (p : Model) (s : Finset ℤ) (G : Kernel) (a : Axis) :
    orient a (recovered p s G) = axisRecovered p s G a := by
  simp only [recovered,surviving,axisRecovered,map_smul,map_sum,orient_current]

theorem axis_replacement (hh : p.h = 0) (hu : p.U ≠ 0)
    (hs : Covers s G) (hG : Symmetric G) (a : Axis) :
    Derives p (orient a (primitive p s G))
      (axisRecovered p s G a + orient a (remainderOp p s G)) := by
  have h := (replacement hh hu hs hG).rotated hh a
  rw [map_add,orient_recovered] at h
  exact h

theorem axis_old (hh : p.h = 0) (hu : p.U ≠ 0)
    (hs : Covers s G) (hG : Symmetric G) (a : Axis) (w : Word) :
    Derives p (orient a (primitive p s G) * old (oldScale p) w)
      ((axisRecovered p s G a + orient a (remainderOp p s G)) * old (oldScale p) w +
        orient a (primitive p s G) * oldDiff (oldScale p) w) :=
  (axis_replacement hh hu hs hG a).mul (derives_old hh _ w)

theorem axis_sum {ι : Type*} (hh : p.h = 0) (hu : p.U ≠ 0)
    (t : Finset ι) (s : ι → Finset ℤ) (G : ι → Kernel) (w : ι → Word) (a : Axis)
    (hs : ∀ i ∈ t, Covers (s i) (G i)) (hG : ∀ i ∈ t, Symmetric (G i)) :
    Derives p (∑ i ∈ t, orient a (primitive p (s i) (G i)) * old (oldScale p) (w i))
      (∑ i ∈ t, ((axisRecovered p (s i) (G i) a + orient a (remainderOp p (s i) (G i))) *
        old (oldScale p) (w i) + orient a (primitive p (s i) (G i)) * oldDiff (oldScale p) (w i))) :=
  Derives.sum t (fun i hi => axis_old hh hu (hs i hi) (hG i hi) a _)

end Hubbard.Line.Cubic
