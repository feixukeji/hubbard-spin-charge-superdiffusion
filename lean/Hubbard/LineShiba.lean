module

public import Hubbard.LineShibaBox

/-!
# Shiba automorphism of the completed infinite-chain CAR algebra

The closure of the pairs related on sufficiently large boxes is a
closed star subalgebra in the product. Both projections preserve the
norm and both ranges contain the generators. Their composite gives an
involutive automorphism of the infinite algebra, even though no inner
implementer is required to exist there.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace Hubbard.Line

open CARTrace

namespace Shiba

def pairs : StarSubalgebra ℂ (ChainAlg × ChainAlg) where
  carrier := {z | ∃ X Y : Family, ∃ hx : Quasi X, ∃ hy : Quasi Y,
    Related X Y ∧ ofQuasi hx = z.1 ∧ ofQuasi hy = z.2}
  algebraMap_mem' z := by
    refine ⟨z • 1, z • 1, Quasi.one.smul z, Quasi.one.smul z, ?_, ?_, ?_⟩
    · exact Eventually.of_forall fun n => by rw [Pi.smul_apply, Pi.one_apply, map_smul, map_one]
    · rw [ofQuasi_smul Quasi.one, ofQuasi_one]
      exact (Algebra.algebraMap_eq_smul_one z).symm
    · rw [ofQuasi_smul Quasi.one, ofQuasi_one]
      exact (Algebra.algebraMap_eq_smul_one z).symm
  add_mem' := by
    rintro u v ⟨X,Y,hx,hy,h,h₁,h₂⟩ ⟨A,B,ha,hb,g,g₁,g₂⟩
    refine ⟨X+A, Y+B, hx.add ha, hy.add hb, h.add g, ?_, ?_⟩
    · rw [ofQuasi_add hx ha, h₁, g₁]; rfl
    · rw [ofQuasi_add hy hb, h₂, g₂]; rfl
  mul_mem' := by
    rintro u v ⟨X,Y,hx,hy,h,h₁,h₂⟩ ⟨A,B,ha,hb,g,g₁,g₂⟩
    refine ⟨X*A, Y*B, hx.mul ha, hy.mul hb, h.mul g, ?_, ?_⟩
    · rw [ofQuasi_mul hx ha, h₁, g₁]; rfl
    · rw [ofQuasi_mul hy hb, h₂, g₂]; rfl
  star_mem' := by
    rintro u ⟨X,Y,hx,hy,h,h₁,h₂⟩
    refine ⟨star X, star Y, hx.adjoint, hy.adjoint, h.adjoint, ?_, ?_⟩
    · rw [ofQuasi_star hx, h₁]; rfl
    · rw [ofQuasi_star hy, h₂]; rfl

abbrev graph := pairs.topologicalClosure

theorem mem_graph {X Y : Family} (h : Related X Y) (hx : Quasi X) (hy : Quasi Y) :
    (ofQuasi hx, ofQuasi hy) ∈ graph :=
  pairs.le_topologicalClosure ⟨X,Y,hx,hy,h,rfl,rfl⟩

theorem gen_graph (i : ℤ) (s : Spin) :
    (annihilate i s, Hubbard.shiba annihilate lineParity i s) ∈ graph := by
  have hi : ∀ᶠ n in atTop, colour n (site n i) = lineParity i :=
    (eventually_ge_atTop i.natAbs).mono fun n hn => by
      rw [colour, pos_site (box_mono hn (mem_box_natAbs i))]
  cases s with
  | up =>
    change (annihilate i .up, annihilate i .up) ∈ graph
    apply mem_graph _ (local_destroy i .up).quasi (local_destroy i .up).quasi
    exact Eventually.of_forall fun n => onBox_gen n (site n i) .up
  | down =>
    have h := (local_destroy i .down).quasi
    cases hi' : lineParity i with
    | false =>
      rw [Hubbard.shiba, hi', ite_eq_right (by decide), annihilate, ← ofQuasi_star]
      refine mem_graph ?_ h h.adjoint
      filter_upwards [hi] with n hn
      simp only [destroy, onBox_gen, Hubbard.shiba, hn, hi', Bool.false_eq_true,
        ite_false, Pi.star_apply]
    | true =>
      rw [Hubbard.shiba, hi', ite_eq_left rfl, annihilate, ← ofQuasi_star, ← ofQuasi_neg]
      refine mem_graph ?_ h h.adjoint.neg
      filter_upwards [hi] with n hn
      simp only [destroy, onBox_gen, Hubbard.shiba, hn, hi', ite_true,
        Pi.neg_apply, Pi.star_apply]

theorem norm_eq (z : graph) : ‖z.val.1‖ = ‖z.val.2‖ := by
  have hc : IsClosed {w : ChainAlg × ChainAlg | ‖w.1‖ = ‖w.2‖} :=
    isClosed_eq continuous_fst.norm continuous_snd.norm
  refine closure_minimal (s := (pairs : Set (ChainAlg × ChainAlg))) ?_ hc z.property
  rintro w ⟨X,Y,hx,hy,h,h₁,h₂⟩
  change ‖w.1‖ = ‖w.2‖
  rw [← h₁, ← h₂]
  exact h.norm_eq hx hy

theorem dist_eq (u v : graph) : dist u.val.1 v.val.1 = dist u.val.2 v.val.2 := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_eq (u-v)

def left : graph →⋆ₐ[ℂ] ChainAlg :=
  (StarAlgHom.fst ℂ ChainAlg ChainAlg).comp graph.subtype

def right : graph →⋆ₐ[ℂ] ChainAlg :=
  (StarAlgHom.snd ℂ ChainAlg ChainAlg).comp graph.subtype

theorem left_isometry : Isometry left := by
  refine isometry_iff_dist_eq.mpr fun u v => ?_
  change dist u.val.1 v.val.1 = dist u.val v.val
  rw [Prod.dist_eq, dist_eq u v, max_self]

theorem right_isometry : Isometry right := by
  refine isometry_iff_dist_eq.mpr fun u v => ?_
  change dist u.val.2 v.val.2 = dist u.val v.val
  rw [Prod.dist_eq, dist_eq u v, max_self]

theorem bijective_of_generators (f : graph →⋆ₐ[ℂ] ChainAlg) (hf : Isometry f)
    (hg : ∀ i s, annihilate i s ∈ f.range) : Function.Bijective f := by
  refine ⟨hf.injective, fun x => ?_⟩
  have hle : alg annihilate Set.univ ≤ f.range := by
    apply StarAlgebra.adjoin_le
    rintro y ⟨i, _, s, rfl⟩
    exact hg i s
  exact closure_minimal hle hf.isClosedEmbedding.isClosed_range (dense_car x)

theorem right_mem (i : ℤ) (s : Spin) : annihilate i s ∈ right.range := by
  have h : Hubbard.shiba annihilate lineParity i s ∈ right.range :=
    ⟨⟨_, gen_graph i s⟩, rfl⟩
  cases s with
  | up => exact h
  | down =>
    cases hi : lineParity i
    · simp only [Hubbard.shiba, hi, Bool.false_eq_true, ite_false] at h
      simpa only [star_star] using star_mem h
    · simp only [Hubbard.shiba, hi, ite_true] at h
      simpa only [neg_neg, star_star] using star_mem (neg_mem h)

def leftEquiv : graph ≃⋆ₐ[ℂ] ChainAlg :=
  StarAlgEquiv.ofBijective left (bijective_of_generators left left_isometry
    fun i s => ⟨⟨_, gen_graph i s⟩, rfl⟩)

def rightEquiv : graph ≃⋆ₐ[ℂ] ChainAlg :=
  StarAlgEquiv.ofBijective right (bijective_of_generators right right_isometry right_mem)

end Shiba

open Shiba

/-- Infinite-volume particle–hole substitution, acting on the entire algebra. -/
def shibaEquiv : ChainAlg ≃⋆ₐ[ℂ] ChainAlg := leftEquiv.symm.trans rightEquiv

theorem shibaEquiv_iff {x y : ChainAlg} : shibaEquiv x = y ↔ (x,y) ∈ graph := by
  constructor
  · rintro rfl
    let z := leftEquiv.symm x
    have he : z.val.1 = x := leftEquiv.apply_symm_apply x
    have h : (z.val.1, shibaEquiv x) ∈ graph := z.property
    rwa [he] at h
  · intro h
    let z : graph := ⟨(x,y), h⟩
    change rightEquiv (leftEquiv.symm (leftEquiv z)) = rightEquiv z
    rw [StarAlgEquiv.symm_apply_apply]

@[simp] theorem shibaEquiv_annihilate (x : ℤ) (s : Spin) :
    shibaEquiv (annihilate x s) = Hubbard.shiba annihilate lineParity x s :=
  shibaEquiv_iff.mpr (gen_graph x s)

theorem shibaEquiv_twice : shibaEquiv.trans shibaEquiv = StarAlgEquiv.refl ℂ ChainAlg := by
  apply ChainAlg.equiv_ext
  intro i s
  change shibaEquiv (shibaEquiv (annihilate i s)) = annihilate i s
  cases s <;> cases h : lineParity i <;> simp [Hubbard.shiba, h, map_star]

@[simp] theorem shibaEquiv_involutive (x : ChainAlg) : shibaEquiv (shibaEquiv x) = x :=
  congrArg (fun f : ChainAlg ≃⋆ₐ[ℂ] ChainAlg => f x) shibaEquiv_twice

@[elab_as_elim] theorem shibaEquiv_induction_on {P : ChainAlg → ChainAlg → Prop} (x : ChainAlg)
    (closed : IsClosed {z : ChainAlg × ChainAlg | P z.1 z.2})
    (rep : ∀ {X Y : Family}, Related X Y → ∀ hx : Quasi X, ∀ hy : Quasi Y,
      P (ofQuasi hx) (ofQuasi hy)) : P x (shibaEquiv x) := by
  refine closure_minimal (s := (pairs : Set (ChainAlg × ChainAlg))) ?_ closed
    (shibaEquiv_iff.mp (rfl : shibaEquiv x = shibaEquiv x))
  rintro z ⟨X,Y,hx,hy,h,h₁,h₂⟩
  change P z.1 z.2
  rw [← h₁, ← h₂]
  exact rep h hx hy

theorem state_shiba (p : Model) (x : ChainAlg) :
    state p.shiba (shibaEquiv x) = state p x := by
  induction x using shibaEquiv_induction_on with
  | closed =>
    exact isClosed_eq ((state p.shiba).continuous.comp continuous_snd)
      ((state p).continuous.comp continuous_fst)
  | rep h hx hy => exact (h.state p hx hy).symm

theorem shibaEquiv_flow (p : Model) (t : ℝ) (x : ChainAlg) :
    shibaEquiv (flow p t x) = flow p.shiba t (shibaEquiv x) := by
  induction x using shibaEquiv_induction_on with
  | closed =>
    exact isClosed_eq ((StarAlgEquiv.isometry shibaEquiv).continuous.comp
      ((flow_isometry p t).continuous.comp continuous_fst))
      ((flow_isometry p.shiba t).continuous.comp continuous_snd)
  | rep h hx hy =>
    rw [flow_ofQuasi, flow_ofQuasi]
    exact shibaEquiv_iff.mpr (mem_graph (h.act p t) _ _)

end Hubbard.Line

