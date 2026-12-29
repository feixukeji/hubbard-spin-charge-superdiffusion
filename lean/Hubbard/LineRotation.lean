module

public import Hubbard.LineRotationBox

/-!
# Infinite-chain spin symmetry

The finite-volume CAR norm comparison makes both projections of the
closed graph isometries. The reverse spin rotation recovers all
generators in the second projection, giving surjectivity. At zero
field the resulting automorphism preserves both state and dynamics.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open CARTrace

variable {a : Rotation.Group} {X Y : Family}

namespace Rotation

/-- Pairs of quasi-local representatives related by spin rotation. -/
def pairs (a : Rotation.Group) : StarSubalgebra ℂ (ChainAlg × ChainAlg) where
  carrier := {z | ∃ X Y : Family, ∃ hx : Quasi X, ∃ hy : Quasi Y,
    Related a X Y ∧ ofQuasi hx = z.1 ∧ ofQuasi hy = z.2}
  algebraMap_mem' z := by
    refine ⟨z • 1, z • 1, Quasi.one.smul z, Quasi.one.smul z,
      (Related.one a).smul z, ?_, ?_⟩ <;>
      rw [ofQuasi_smul Quasi.one, ofQuasi_one] <;>
      exact (Algebra.algebraMap_eq_smul_one z).symm
  add_mem' := by
    rintro u v ⟨X,Y,hx,hy,h,h₁,h₂⟩ ⟨U,V,hu,hv,g,g₁,g₂⟩
    refine ⟨X + U, Y + V, hx.add hu, hy.add hv, h.add g, ?_, ?_⟩
    · rw [ofQuasi_add hx hu, h₁, g₁]; rfl
    · rw [ofQuasi_add hy hv, h₂, g₂]; rfl
  mul_mem' := by
    rintro u v ⟨X,Y,hx,hy,h,h₁,h₂⟩ ⟨U,V,hu,hv,g,g₁,g₂⟩
    refine ⟨X * U, Y * V, hx.mul hu, hy.mul hv, h.mul g, ?_, ?_⟩
    · rw [ofQuasi_mul hx hu, h₁, g₁]; rfl
    · rw [ofQuasi_mul hy hv, h₂, g₂]; rfl
  star_mem' := by
    rintro u ⟨X,Y,hx,hy,h,h₁,h₂⟩
    refine ⟨star X, star Y, hx.adjoint, hy.adjoint, h.adjoint, ?_, ?_⟩
    · rw [ofQuasi_star hx, h₁]; rfl
    · rw [ofQuasi_star hy, h₂]; rfl

abbrev graph (a : Rotation.Group) := (pairs a).topologicalClosure

theorem mem_graph (h : Related a X Y) (hx : Quasi X) (hy : Quasi Y) :
    (ofQuasi hx, ofQuasi hy) ∈ graph a :=
  (pairs a).le_topologicalClosure ⟨X, Y, hx, hy, h, rfl, rfl⟩

theorem gen_graph (a : Rotation.Group) (i : ℤ) (s : Spin) :
    (annihilate i s, rotate a annihilate i s) ∈ graph a :=
  by
    have h := mem_graph (Related.destroy a i s) (local_destroy i s).quasi
      (((local_destroy i .up).quasi.smul _).add ((local_destroy i .down).quasi.smul _))
    rw [rotate, spin_sum]
    rw [ofQuasi_add ((local_destroy i .up).quasi.smul _) ((local_destroy i .down).quasi.smul _),
      ofQuasi_smul (local_destroy i .up).quasi, ofQuasi_smul (local_destroy i .down).quasi] at h
    exact h

/-- The norm comparison passes to limits in the product algebra. -/
theorem norm_eq (z : graph a) : ‖z.val.1‖ = ‖z.val.2‖ := by
  have hc : IsClosed {w : ChainAlg × ChainAlg | ‖w.1‖ = ‖w.2‖} :=
    isClosed_eq continuous_fst.norm continuous_snd.norm
  refine closure_minimal (s := (pairs a : Set (ChainAlg × ChainAlg))) ?_ hc z.property
  rintro w ⟨X,Y,hx,hy,h,h₁,h₂⟩
  change ‖w.1‖ = ‖w.2‖
  rw [← h₁, ← h₂]
  exact h.norm_eq hx hy

theorem dist_eq (u v : graph a) : dist u.val.1 v.val.1 = dist u.val.2 v.val.2 := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_eq (u-v)

def left (a : Rotation.Group) : graph a →⋆ₐ[ℂ] ChainAlg :=
  (StarAlgHom.fst ℂ ChainAlg ChainAlg).comp (graph a).subtype

def right (a : Rotation.Group) : graph a →⋆ₐ[ℂ] ChainAlg :=
  (StarAlgHom.snd ℂ ChainAlg ChainAlg).comp (graph a).subtype

theorem left_isometry (a : Rotation.Group) : Isometry (left a) := by
  refine isometry_iff_dist_eq.mpr fun u v => ?_
  change dist u.val.1 v.val.1 = dist u.val v.val
  rw [Prod.dist_eq, dist_eq u v, max_self]

theorem right_isometry (a : Rotation.Group) : Isometry (right a) := by
  refine isometry_iff_dist_eq.mpr fun u v => ?_
  change dist u.val.2 v.val.2 = dist u.val v.val
  rw [Prod.dist_eq, dist_eq u v, max_self]

theorem bijective_of_generators (f : graph a →⋆ₐ[ℂ] ChainAlg) (hf : Isometry f)
    (hg : ∀ i s, annihilate i s ∈ f.range) : Function.Bijective f := by
  refine ⟨hf.injective, fun x => ?_⟩
  have hle : alg annihilate Set.univ ≤ f.range := by
    apply StarAlgebra.adjoin_le
    rintro y ⟨i, _, s, rfl⟩
    exact hg i s
  exact closure_minimal hle hf.isClosedEmbedding.isClosed_range (dense_car x)

def leftEquiv (a : Rotation.Group) : graph a ≃⋆ₐ[ℂ] ChainAlg :=
  StarAlgEquiv.ofBijective (left a) (bijective_of_generators (left a) (left_isometry a)
    fun i s => ⟨⟨_, gen_graph a i s⟩, rfl⟩)

def rightEquiv (a : Rotation.Group) : graph a ≃⋆ₐ[ℂ] ChainAlg :=
  StarAlgEquiv.ofBijective (right a) (bijective_of_generators (right a) (right_isometry a)
    fun i s => by
      have hg (t : Spin) : rotate a annihilate i t ∈ (right a).range :=
        ⟨⟨_, gen_graph a i t⟩, rfl⟩
      rw [← reverse a annihilate i s, rotate, spin_sum]
      exact add_mem ((right a).range.smul_mem (hg _) _) ((right a).range.smul_mem (hg _) _))

end Rotation

open Rotation

/-- A unitary rotation on the spin index acts on the completed infinite chain. -/
def spinRotation (a : Rotation.Group) : ChainAlg ≃⋆ₐ[ℂ] ChainAlg :=
  (leftEquiv a).symm.trans (rightEquiv a)

theorem spinRotation_iff {x y : ChainAlg} : spinRotation a x = y ↔ (x,y) ∈ graph a := by
  constructor
  · rintro rfl
    let z := (leftEquiv a).symm x
    have he : z.val.1 = x := (leftEquiv a).apply_symm_apply x
    have h : (z.val.1, spinRotation a x) ∈ graph a := z.property
    rwa [he] at h
  · intro h
    let z : graph a := ⟨(x,y), h⟩
    change rightEquiv a ((leftEquiv a).symm (leftEquiv a z)) = rightEquiv a z
    rw [StarAlgEquiv.symm_apply_apply]

theorem spinRotation_ofQuasi (h : Related a X Y) (hx : Quasi X) (hy : Quasi Y) :
    spinRotation a (ofQuasi hx) = ofQuasi hy :=
  spinRotation_iff.mpr (mem_graph h hx hy)

@[simp] theorem spinRotation_annihilate (a : Rotation.Group) (i : ℤ) (s : Spin) :
    spinRotation a (annihilate i s) = rotate a annihilate i s :=
  spinRotation_iff.mpr (gen_graph a i s)

@[elab_as_elim] theorem spinRotation_induction_on {P : ChainAlg → ChainAlg → Prop} (x : ChainAlg)
    (closed : IsClosed {z : ChainAlg × ChainAlg | P z.1 z.2})
    (rep : ∀ {X Y : Family}, Related a X Y → ∀ hx : Quasi X, ∀ hy : Quasi Y,
      P (ofQuasi hx) (ofQuasi hy)) : P x (spinRotation a x) := by
  refine closure_minimal (s := (pairs a : Set (ChainAlg × ChainAlg))) ?_ closed
    (spinRotation_iff.mp (rfl : spinRotation a x = spinRotation a x))
  rintro z ⟨X,Y,hx,hy,h,h₁,h₂⟩
  change P z.1 z.2
  rw [← h₁, ← h₂]
  exact rep h hx hy

theorem state_spinRotation (p : Model) (hh : p.h = 0) (a : Rotation.Group) (x : ChainAlg) :
    state p (spinRotation a x) = state p x := by
  induction x using spinRotation_induction_on (a := a) with
  | closed =>
    exact isClosed_eq ((state p).continuous.comp continuous_snd)
      ((state p).continuous.comp continuous_fst)
  | rep h hx hy => exact (h.state p hh hx hy).symm

theorem spinRotation_flow (p : Model) (hh : p.h = 0) (a : Rotation.Group) (t : ℝ)
    (x : ChainAlg) : spinRotation a (flow p t x) = flow p t (spinRotation a x) := by
  induction x using spinRotation_induction_on (a := a) with
  | closed =>
    exact isClosed_eq ((StarAlgEquiv.isometry (spinRotation a)).continuous.comp
      ((flow_isometry p t).continuous.comp continuous_fst))
      ((flow_isometry p t).continuous.comp continuous_snd)
  | rep h hx hy =>
    rw [flow_ofQuasi, flow_ofQuasi]
    exact spinRotation_iff.mpr (mem_graph (h.act p hh t) _ _)

theorem spinRotation_translate (a : Rotation.Group) (i : ℤ) (x : ChainAlg) :
    spinRotation a (translate i x) = translate i (spinRotation a x) := by
  have he : (translate i).trans (spinRotation a) = (spinRotation a).trans (translate i) := by
    apply ChainAlg.equiv_ext
    intro j s
    simp only [StarAlgEquiv.trans_apply, translate_annihilate, spinRotation_annihilate,
      rotate, map_sum, map_smul]
  exact congrArg (fun f : ChainAlg ≃⋆ₐ[ℂ] ChainAlg => f x) he

end Hubbard.Line
