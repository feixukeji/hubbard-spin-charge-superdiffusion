module

public import Hubbard.ChainGeneration
public import Hubbard.LineTranslation
public import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# Translation on the infinite CAR algebra

We take the closed graph of translation on coherent local representatives.
The finite-volume CAR comparison gives equality of the two norms on the
graph. Each projection is therefore an isometry with closed range. Both
ranges contain every integer-site generator, so both projections are onto.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line

open CARTrace

variable {a : ℤ} {X Y : Family}

namespace Translation

/-- Pairs of coherent local expressions related by spatial translation. -/
def pairs (a : ℤ) : StarSubalgebra ℂ (ChainAlg × ChainAlg) where
  carrier := {z | ∃ X Y : Family, ∃ hx : Local X, ∃ hy : Local Y,
    Translates a X Y ∧ ofQuasi hx.quasi = z.1 ∧ ofQuasi hy.quasi = z.2}
  algebraMap_mem' z := by
    refine ⟨z • 1, z • 1, Local.one.smul z, Local.one.smul z,
      (Translates.one a).smul z, ?_, ?_⟩ <;>
      rw [ofQuasi_smul Quasi.one, ofQuasi_one] <;>
      exact (Algebra.algebraMap_eq_smul_one z).symm
  add_mem' := by
    rintro u v ⟨X,Y,hx,hy,h,h₁,h₂⟩ ⟨U,V,hu,hv,g,g₁,g₂⟩
    refine ⟨X + U, Y + V, hx.add hu, hy.add hv, h.add g, ?_, ?_⟩
    · rw [ofQuasi_add hx.quasi hu.quasi, h₁, g₁]; rfl
    · rw [ofQuasi_add hy.quasi hv.quasi, h₂, g₂]; rfl
  mul_mem' := by
    rintro u v ⟨X,Y,hx,hy,h,h₁,h₂⟩ ⟨U,V,hu,hv,g,g₁,g₂⟩
    refine ⟨X * U, Y * V, hx.mul hu, hy.mul hv, h.mul g, ?_, ?_⟩
    · rw [ofQuasi_mul hx.quasi hu.quasi, h₁, g₁]; rfl
    · rw [ofQuasi_mul hy.quasi hv.quasi, h₂, g₂]; rfl
  star_mem' := by
    rintro u ⟨X,Y,hx,hy,h,h₁,h₂⟩
    refine ⟨star X, star Y, hx.adjoint, hy.adjoint, h.adjoint, ?_, ?_⟩
    · rw [ofQuasi_star hx.quasi, h₁]; rfl
    · rw [ofQuasi_star hy.quasi, h₂]; rfl

abbrev graph (a : ℤ) := (pairs a).topologicalClosure

theorem mem_graph (h : Translates a X Y) (hx : Local X) (hy : Local Y) :
    (ofQuasi hx.quasi, ofQuasi hy.quasi) ∈ graph a :=
  (pairs a).le_topologicalClosure ⟨X, Y, hx, hy, h, rfl, rfl⟩

theorem gen_graph (a i : ℤ) (s : Spin) :
    (annihilate i s, annihilate (i+a) s) ∈ graph a :=
  mem_graph (Translates.destroy a i s) (local_destroy _ _) (local_destroy _ _)

/-- The norm comparison passes to limits in the product algebra. -/
theorem norm_eq (z : graph a) : ‖z.val.1‖ = ‖z.val.2‖ := by
  have hc : IsClosed {w : ChainAlg × ChainAlg | ‖w.1‖ = ‖w.2‖} :=
    isClosed_eq continuous_fst.norm continuous_snd.norm
  refine closure_minimal (s := (pairs a : Set (ChainAlg × ChainAlg))) ?_ hc z.property
  rintro w ⟨X,Y,hx,hy,h,h₁,h₂⟩
  change ‖w.1‖ = ‖w.2‖
  rw [← h₁, ← h₂, norm_ofQuasi, norm_ofQuasi]
  exact h.norm_eq hx hy

theorem dist_eq (u v : graph a) : dist u.val.1 v.val.1 = dist u.val.2 v.val.2 := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_eq (u-v)

def left (a : ℤ) : graph a →⋆ₐ[ℂ] ChainAlg :=
  (StarAlgHom.fst ℂ ChainAlg ChainAlg).comp (graph a).subtype

def right (a : ℤ) : graph a →⋆ₐ[ℂ] ChainAlg :=
  (StarAlgHom.snd ℂ ChainAlg ChainAlg).comp (graph a).subtype

theorem left_isometry (a : ℤ) : Isometry (left a) := by
  refine isometry_iff_dist_eq.mpr fun u v => ?_
  change dist u.val.1 v.val.1 = dist u.val v.val
  rw [Prod.dist_eq, dist_eq u v, max_self]

theorem right_isometry (a : ℤ) : Isometry (right a) := by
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

def leftEquiv (a : ℤ) : graph a ≃⋆ₐ[ℂ] ChainAlg :=
  StarAlgEquiv.ofBijective (left a) (bijective_of_generators (left a) (left_isometry a)
    fun i s => ⟨⟨_, gen_graph a i s⟩, rfl⟩)

def rightEquiv (a : ℤ) : graph a ≃⋆ₐ[ℂ] ChainAlg :=
  StarAlgEquiv.ofBijective (right a) (bijective_of_generators (right a) (right_isometry a)
    fun i s => ⟨⟨_, gen_graph a (i-a) s⟩, congrArg (fun j => annihilate j s) (sub_add_cancel i a)⟩)

end Translation

open Translation

/-- Spatial translation by the integer `a`, acting on the entire infinite chain. -/
def translate (a : ℤ) : ChainAlg ≃⋆ₐ[ℂ] ChainAlg :=
  (leftEquiv a).symm.trans (rightEquiv a)

theorem translate_iff {x y : ChainAlg} : translate a x = y ↔ (x,y) ∈ graph a := by
  constructor
  · rintro rfl
    let z := (leftEquiv a).symm x
    have he : z.val.1 = x := (leftEquiv a).apply_symm_apply x
    have h : (z.val.1, translate a x) ∈ graph a := z.property
    rwa [he] at h
  · intro h
    let z : graph a := ⟨(x,y), h⟩
    change rightEquiv a ((leftEquiv a).symm (leftEquiv a z)) = rightEquiv a z
    rw [StarAlgEquiv.symm_apply_apply]

theorem translate_ofQuasi (h : Translates a X Y) (hx : Local X) (hy : Local Y) :
    translate a (ofQuasi hx.quasi) = ofQuasi hy.quasi :=
  translate_iff.mpr (mem_graph h hx hy)

@[simp] theorem translate_annihilate (a i : ℤ) (s : Spin) :
    translate a (annihilate i s) = annihilate (i+a) s :=
  translate_iff.mpr (gen_graph a i s)

@[elab_as_elim] theorem translate_induction_on {P : ChainAlg → ChainAlg → Prop} (x : ChainAlg)
    (closed : IsClosed {z : ChainAlg × ChainAlg | P z.1 z.2})
    (localCase : ∀ {X Y : Family}, Translates a X Y → ∀ hx : Local X, ∀ hy : Local Y,
      P (ofQuasi hx.quasi) (ofQuasi hy.quasi)) : P x (translate a x) := by
  refine closure_minimal (s := (pairs a : Set (ChainAlg × ChainAlg))) ?_ closed
    (translate_iff.mp (rfl : translate a x = translate a x))
  rintro z ⟨X,Y,hx,hy,h,h₁,h₂⟩
  change P z.1 z.2
  rw [← h₁, ← h₂]
  exact localCase h hx hy

@[simp] theorem norm_translate (a : ℤ) (x : ChainAlg) : ‖translate a x‖ = ‖x‖ :=
  StarAlgEquiv.norm_map (translate a) x

theorem continuous_translate (a : ℤ) : Continuous (translate a) :=
  (StarAlgEquiv.isometry (translate a)).continuous

theorem ChainAlg.equiv_ext {f g : ChainAlg ≃⋆ₐ[ℂ] ChainAlg}
    (hg : ∀ i s, f (annihilate i s) = g (annihilate i s)) : f = g := by
  refine StarAlgEquiv.ext fun x => ?_
  induction x using ChainAlg.induction_on with
  | closed =>
    exact isClosed_eq (StarAlgEquiv.isometry f).continuous (StarAlgEquiv.isometry g).continuous
  | gen i s => exact hg i s
  | scalar z => rw [AlgHomClass.commutes, AlgHomClass.commutes]
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | mul u v hu hv => rw [map_mul, map_mul, hu, hv]
  | adjoint u hu => rw [map_star, map_star, hu]

@[simp] theorem translate_zero : translate 0 = StarAlgEquiv.refl ℂ ChainAlg := by
  apply ChainAlg.equiv_ext
  intro i s
  rw [translate_annihilate, add_zero]
  rfl

theorem translate_add (a b : ℤ) :
    translate (a+b) = (translate a).trans (translate b) := by
  apply ChainAlg.equiv_ext
  intro i s
  rw [StarAlgEquiv.trans_apply, translate_annihilate, translate_annihilate,
    translate_annihilate, add_assoc]

theorem translate_add_apply (a b : ℤ) (x : ChainAlg) :
    translate (a+b) x = translate b (translate a x) := by
  rw [translate_add, StarAlgEquiv.trans_apply]

@[simp] theorem translate_neg (a : ℤ) : translate (-a) = (translate a).symm := by
  refine StarAlgEquiv.ext fun x => ?_
  symm
  apply (translate a).symm_apply_eq.mpr
  rw [← translate_add_apply, neg_add_cancel, translate_zero]
  rfl

end Hubbard.Line
