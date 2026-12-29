module

public import Hubbard.LineGibbsClustering
public import Hubbard.ChainEmbedding
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Faithfulness of the infinite Gibbs state

A unital representation of the chain is isometric on each finite matrix
algebra by simplicity. Density gives the assertion on the completion. In
the thermal representation, a vector of zero Gibbs norm annihilates all
right translates of the cyclic vector by the local imaginary-time identity.
Thus its left action vanishes, which forces the observable itself to vanish.
This also applies at inverse temperature zero.
-/

@[expose] public section
noncomputable section

open Filter Topology UniformSpace
open scoped Matrix.Norms.L2Operator ComplexOrder CStarAlgebra
namespace Hubbard.Line

theorem representation_isometry {D : Type*} [CStarAlgebra D] [Nontrivial D]
    (π : ChainAlg →⋆ₐ[ℂ] D) : Isometry π := by
  refine AddMonoidHomClass.isometry_of_norm π (fun a => ?_)
  have hs : {a : ChainAlg | ∃ X : Family, ∃ hx : Local X, ofQuasi hx.quasi = a} ⊆
      {a : ChainAlg | ‖π a‖ = ‖a‖} := by
    rintro _ ⟨X,hx,rfl⟩
    obtain ⟨n,hn⟩ := hx.boxEmbed_eventually.exists
    change ‖π (ofQuasi hx.quasi)‖ = ‖ofQuasi hx.quasi‖
    rw [← hn,norm_boxEmbed]
    let f := π.comp (boxEmbed n)
    have hf : Function.Injective f := RingHom.injective f.toAlgHom.toRingHom
    exact NonUnitalStarAlgHom.norm_map f hf _
  exact closure_minimal hs (isClosed_eq (map_continuous π).norm continuous_norm) (dense_local a)

variable (p : Model)
abbrev ThermalSpace := (positiveState p).GNS

/-- Canonical vector of the uncentred, infinite-volume representation. -/
def thermalVector (a : ChainAlg) : ThermalSpace p :=
  ((positiveState p).toPreGNS a : (positiveState p).PreGNS)

def thermalRepresentation : ChainAlg →⋆ₐ[ℂ] (ThermalSpace p →L[ℂ] ThermalSpace p) :=
  (positiveState p).gnsStarAlgHom

theorem norm_thermalVector (a : ChainAlg) : ‖thermalVector p a‖ = stateNorm p a := by
  rw [thermalVector, Completion.norm_coe]
  rfl

theorem nontrivial_thermalSpace : Nontrivial (ThermalSpace p) := by
  refine ⟨thermalVector p 1,0,fun he => ?_⟩
  have h := norm_thermalVector p 1
  rw [he,norm_zero,stateNorm_one] at h
  exact zero_ne_one h

theorem thermalRepresentation_isometry : Isometry (thermalRepresentation p) := by
  let := nontrivial_thermalSpace p
  exact representation_isometry (D := ThermalSpace p →L[ℂ] ThermalSpace p) (thermalRepresentation p)

theorem thermalRepresentation_apply (a b : ChainAlg) :
    thermalRepresentation p a (thermalVector p b) = thermalVector p (a*b) := by
  change (positiveState p).gnsNonUnitalStarAlgHom a
    (↑((positiveState p).toPreGNS b) : ThermalSpace p) = _
  rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe]
  rfl

theorem denseRange_thermalVector : DenseRange (thermalVector p) := by
  intro v
  have h : Set.range ((↑) : (positiveState p).PreGNS → ThermalSpace p) ⊆
      Set.range (thermalVector p) := by
    rintro _ ⟨w,rfl⟩
    exact ⟨(positiveState p).ofPreGNS w,rfl⟩
  exact closure_mono h (Completion.denseRange_coe v)

theorem thermalRepresentation_cyclic :
    DenseRange (fun a => thermalRepresentation p a (thermalVector p 1)) := by
  simpa only [thermalRepresentation_apply,mul_one] using
    (show DenseRange (fun a => thermalVector p a) from denseRange_thermalVector p)

theorem stateNorm_zero_mul {a : ChainAlg} (h : stateNorm p a = 0) (b : ChainAlg) :
    state p (star (a*b) * (a*b)) = 0 := by
  have hz (y : ChainAlg) : state p (star a * y) = 0 := by
    exact norm_le_zero_iff.mp ((norm_state_inner_le p a y).trans (by rw [h,zero_mul]))
  have hs : {x : ChainAlg | ∃ X : Family, ∃ hx : Local X, ofQuasi hx.quasi = x} ⊆
      {x : ChainAlg | state p (star (a*x) * (a*x)) = 0} := by
    rintro _ ⟨X,hx,rfl⟩
    change state p (star (a*ofQuasi hx.quasi) * (a*ofQuasi hx.quasi)) = 0
    rw [star_mul, mul_assoc, ← ofQuasi_star, state_kms_local p hx.adjoint, mul_assoc]
    exact hz _
  apply closure_minimal hs _ (dense_local b)
  apply isClosed_eq
  · fun_prop
  · exact continuous_const

theorem thermalRepresentation_separating {a : ChainAlg}
    (h : thermalRepresentation p a (thermalVector p 1) = 0) : a = 0 := by
  rw [thermalRepresentation_apply,mul_one] at h
  have hz : stateNorm p a = 0 := by rw [← norm_thermalVector,h,norm_zero]
  apply (thermalRepresentation_isometry p).injective
  rw [map_zero]
  apply ContinuousLinearMap.ext
  have hs : Set.range (thermalVector p) ⊆
      {x : ThermalSpace p | thermalRepresentation p a x = (0 : ThermalSpace p →L[ℂ] ThermalSpace p) x} := by
    rintro _ ⟨b,rfl⟩
    change thermalRepresentation p a (thermalVector p b) = 0
    rw [thermalRepresentation_apply,← norm_eq_zero,norm_thermalVector,stateNorm,
      stateNorm_zero_mul p hz,Complex.zero_re,Real.sqrt_zero]
  exact fun v => closure_minimal hs
    (isClosed_eq (thermalRepresentation p a).continuous continuous_const) (denseRange_thermalVector p v)

@[simp] theorem stateNorm_eq_zero_iff {a : ChainAlg} : stateNorm p a = 0 ↔ a = 0 := by
  refine ⟨fun h => thermalRepresentation_separating p ?_,fun h => by simp [h,stateNorm]⟩
  rw [thermalRepresentation_apply,mul_one,← norm_eq_zero,norm_thermalVector,h]

theorem state_faithful (a : ChainAlg) : state p (star a * a) = 0 ↔ a = 0 := by
  refine ⟨fun h => (stateNorm_eq_zero_iff p).mp ?_,fun h => by simp [h]⟩
  rw [stateNorm,h,Complex.zero_re,Real.sqrt_zero]

theorem state_square_pos {a : ChainAlg} (ha : a ≠ 0) : 0 < state p (star a * a) :=
  lt_of_le_of_ne (state_square p a) (fun h => ha ((state_faithful p a).mp h.symm))

end Hubbard.Line
