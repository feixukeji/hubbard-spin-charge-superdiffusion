module

public import Hubbard.CubicCovariant
public import Hubbard.CubicPairOrbit

/-!
# The complete one-step generator in relative coordinates

All three new sites are expressed relative to the leftmost endpoint of
the distinguished current bond in the derivative terms. In the old-spin
derivative the anchor is the first spin of the new pair. The current may
occupy any gap in the old word.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic
open Many

variable {m : ℕ} {p : Model} {D ℓ : ℝ} {θ : ℝ → ℝ} {f : Profile m}

theorem sum_cycle {V : Type*} [AddCommMonoid V] (s : Finset ℤ) (v : ℤ → ℤ → ℤ → V) :
    ∑ k ∈ s, ∑ i ∈ s, ∑ j ∈ s, v i j k = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, v i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

def relPrimitive (hh : p.h = 0) (θ : ℝ → ℝ) (D ℓ : ℝ) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :=
  scale p •
    (relSum D ℓ (fun t => ordered (unpacked θ ℓ f t))
        (fun x y z => attach p b a q (spinTriple hh x y z)) +
      (p.U:ℂ)⁻¹ • relPair D ℓ (fun t => F (unpacked θ ℓ f t))
        (fun x z => attach p b a q (colon₂ (jBlock p .z x) (sBlock hh .y z))))

def relResidual (hh : p.h = 0) (θ : ℝ → ℝ) (D ℓ : ℝ) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) :=
  scale p •
    (relSum D ℓ (fun t => off (unpacked θ ℓ f t))
        (fun x y z => attach p b a none (jsTriple hh z x y)) +
      relSum D ℓ (fun t => lastCoeff (unpacked θ ℓ f t))
        (fun x y z => attach p b a none (lastTriple hh y z x)) +
      (p.U:ℂ)⁻¹ •
        (relPair D ℓ (fun t => bondStep (unpacked θ ℓ f t))
          (fun x z => attach p b a none (colon₂ (kBlock hh x) (sBlock hh .y z))) +
         relPair D ℓ (fun t => bondLast (unpacked θ ℓ f t))
          (fun x z => attach p b a none (colon₂ (jBlock p .z x) (jBlock p .y z)))))

def relOld (hh : p.h = 0) (θ : ℝ → ℝ) (D ℓ : ℝ) (f : Profile m)
    (b : Axis) (a : Fin m → Axis) :=
  ∑ i : Fin m, oldScale p • relPrimitive hh θ D ℓ (oldStep i f) b a (some i)

set_option maxHeartbeats 1000000 in
theorem primitive_quotient (hh : p.h = 0) (hf : SpanBound (D+1) f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) (b : Axis) (a : Fin m → Axis) (q : Option (Fin m)) :
    project p (∑ t ∈ box m (D+2),
      orient b (primitive p (window 1 ℓ) (packed θ ℓ f t)) * spinWord p a q t) =
      relPrimitive hh θ D ℓ f b a q := by
  rw [relPrimitive,← transport_ordered hf hi hθ hℓ _ (spin_covariant hh b a q),
    ← transport_F hf hi hθ hℓ _ (jSpin_covariant hh b a q)]
  have hG (t : OldSites m) : Symmetric (packed θ ℓ f t) := kernel_symmetric hθ ℓ _
  simp only [primitive_colon hh _ (hG _),map_add,map_smul,map_sum,add_mul,
    smul_mul_assoc,Finset.sum_mul,Finset.sum_add_distrib,← Finset.smul_sum,
    absSum,absPair,attach]
  refine congrArg (fun z : LineHilbert p => scale p • z) (congrArg₂ (· + ·) ?_ ?_)
  · exact Finset.sum_congr rfl fun t _ => sum_cycle _ (fun i j k =>
      ordered (packed θ ℓ f t) i j k • attach p b a q (spinTriple hh i j k) t)
  · refine congrArg (fun z : LineHilbert p => (p.U:ℂ)⁻¹ • z) ?_
    exact Finset.sum_congr rfl fun t _ => Finset.sum_comm

set_option maxHeartbeats 1000000 in
theorem residual_quotient (hh : p.h = 0) (hf : SpanBound D f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) (b : Axis) (a : Fin m → Axis) :
    project p (indexedResidual p (window 1 ℓ) (box m (D+2)) (packed θ ℓ f) b a) =
      relResidual hh θ D ℓ f b a := by
  rw [relResidual,← transport_off hf.weaken hi hθ hℓ _ (js_covariant hh b a none),
    ← transport_last hf.weaken hi hθ hℓ _ (last_covariant hh b a none),
    ← transport_bondStep hf.weaken hi hθ hℓ _ (kSpin_covariant hh b a none),
    ← transport_bondLast hf.weaken hi hθ hℓ _ (jCurrent_covariant b a none p)]
  simp only [indexedResidual,residual_colon hh,map_add,map_smul,map_sum,add_mul,
    smul_mul_assoc,Finset.sum_mul,Finset.sum_add_distrib,← Finset.smul_sum,
    absSum,absPair,attach,lastCoeff,bondStep,bondLast]
  refine congrArg (fun z : LineHilbert p => scale p • z) (congrArg₂ (· + ·) ?_ ?_)
  · apply congrArg₂ (· + ·) _ rfl
    exact Finset.sum_congr rfl fun t _ => sum_cycle _ (fun i j k =>
      off (packed θ ℓ f t) i j k • attach p b a none (jsTriple hh k i j) t)
  · refine congrArg (fun z : LineHilbert p => (p.U:ℂ)⁻¹ • z) ?_
    apply congrArg₂ (· + ·) <;> exact Finset.sum_congr rfl fun t _ => Finset.sum_comm

theorem old_quotient (hh : p.h = 0) (hf : SpanBound D f) (hi : Stationary f)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) (b : Axis) (a : Fin m → Axis) :
    project p (indexedOld p (window 1 ℓ) (box m (D+2)) (packed θ ℓ f) b a) =
      relOld hh θ D ℓ f b a := by
  rw [indexedOld,map_sum,relOld]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,packed_step,primitive_quotient hh (hf.oldStep i) (hi.oldStep i) hθ hℓ]

theorem relative_generator (hh : p.h = 0) (hu : p.U ≠ 0)
    (hθ : Cutoff θ) (hℓ : 0 < ℓ) (hf : SpanBound D f) (hi : Stationary f)
    (b : Axis) (a : Fin m → Axis) :
    (yangianFlow p).Generates (relPrimitive hh θ D ℓ f b a none)
      (physicalWord p D f b a + pairError p θ D ℓ f b a +
        relResidual hh θ D ℓ f b a + relOld hh θ D ℓ f b a) := by
  have h := word_generator hh hu hθ hℓ hf hi b a
  rw [indexedPrimitive,primitive_quotient hh hf.weaken hi hθ hℓ,
    residual_quotient hh hf hi hθ hℓ,old_quotient hh hf hi hθ hℓ] at h
  exact h

end Hubbard.Line.Cubic
