module

public import Hubbard.RingClustering
public import Hubbard.FockGeneration

/-!
# Spatial translations of the finite periodic CAR algebra

The graph of the shifted generators determines a unique matrix image
by faithfulness of the CAR trace. Addition of displacements follows on
the generators and extends to the entire Fock matrix algebra.
-/

@[expose] public section
noncomputable section

open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock CARTrace

variable {L : ℕ} [NeZero L]

namespace RingShift
def moved (a i : Fin L) := annihilator (i+a)

theorem car (a : Fin L) : CAR (moved a) :=
  (car_chain L).reindex (Equiv.addRight a).toEmbedding

abbrev Graph (a : Fin L) (X Y : Chain.Space L) :=
  Matches annihilator (moved a) Set.univ X Y

omit [NeZero L] in
theorem exists_image (a : Fin L) (X : Chain.Space L) : ∃ Y, Graph a X Y := by
  have h : X ∈ alg annihilator Set.univ := by rw [full_car]; trivial
  unfold alg at h
  induction h using StarAlgebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i,hi,s,rfl⟩ := h
    exact ⟨_, Matches.gen hi s⟩
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_, Matches.one.smul z⟩
  | add _ _ _ _ h k =>
    obtain ⟨_,hy⟩ := h
    obtain ⟨_,hz⟩ := k
    exact ⟨_,hy.add hz⟩
  | mul _ _ _ _ h k =>
    obtain ⟨_,hy⟩ := h
    obtain ⟨_,hz⟩ := k
    exact ⟨_,hy.mul hz⟩
  | star _ _ h =>
    obtain ⟨_,hy⟩ := h
    exact ⟨_,hy.star⟩

theorem image_eq {a : Fin L} {X Y : Chain.Space L} (h : Graph a X Y) :
    (exists_image a X).choose = Y :=
  (exists_image a X).choose_spec.unique_right h (car_chain L) (car a)

def act (a : Fin L) : Chain.Space L →⋆ₐ[ℂ] Chain.Space L where
  toFun X := (exists_image a X).choose
  map_one' := image_eq Matches.one
  map_zero' := image_eq Matches.zero
  map_add' X Y := image_eq ((exists_image a X).choose_spec.add (exists_image a Y).choose_spec)
  map_mul' X Y := image_eq ((exists_image a X).choose_spec.mul (exists_image a Y).choose_spec)
  commutes' z := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact image_eq (Matches.one.smul z)
  map_star' X := image_eq (exists_image a X).choose_spec.star

theorem act_gen (a i : Fin L) (s : Spin) :
    act a (annihilator i s) = annihilator (i+a) s :=
  image_eq (a := a) (Matches.gen (Set.mem_univ i) s)

theorem act_zero (X : Chain.Space L) : act 0 X = X := by
  have h : X ∈ alg annihilator Set.univ := by rw [full_car]; trivial
  unfold alg at h
  induction h using StarAlgebra.adjoin_induction with
  | mem x h => obtain ⟨i,_,s,rfl⟩ := h; rw [act_gen, add_zero]
  | algebraMap z => exact AlgHomClass.commutes _ _
  | add _ _ _ _ hx hy => rw [map_add,hx,hy]
  | mul _ _ _ _ hx hy => rw [map_mul,hx,hy]
  | star _ _ hx => rw [map_star,hx]

theorem act_add (a b : Fin L) (X : Chain.Space L) : act (a+b) X = act a (act b X) := by
  have h : X ∈ alg annihilator Set.univ := by rw [full_car]; trivial
  unfold alg at h
  induction h using StarAlgebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i,_,s,rfl⟩ := h
    rw [act_gen, act_gen, act_gen, add_assoc, add_comm a b]
  | algebraMap z => simp only [AlgHomClass.commutes]
  | add _ _ _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  | mul _ _ _ _ hx hy => rw [map_mul,map_mul,map_mul,hx,hy]
  | star _ _ hx => rw [map_star,map_star,map_star,hx]

end RingShift

open RingShift

def ringShift (a : Fin L) : Chain.Space L ≃⋆ₐ[ℂ] Chain.Space L where
  toFun := RingShift.act a
  invFun := RingShift.act (-a)
  left_inv X := by rw [← RingShift.act_add, neg_add_cancel, RingShift.act_zero]
  right_inv X := by rw [← RingShift.act_add, add_neg_cancel, RingShift.act_zero]
  map_add' := map_add (RingShift.act a)
  map_mul' := map_mul (RingShift.act a)
  map_star' := map_star (RingShift.act a)
  map_smul' := map_smul (RingShift.act a)

theorem ringShift_graph (a : Fin L) (X : Chain.Space L) : Graph a X (ringShift a X) :=
  (exists_image a X).choose_spec

@[simp] theorem ringShift_annihilator (a i : Fin L) (s : Spin) :
    ringShift a (annihilator i s) = annihilator (i+a) s := RingShift.act_gen a i s

@[simp] theorem ringShift_zero (X : Chain.Space L) : ringShift 0 X = X := RingShift.act_zero X

theorem ringShift_add (a b : Fin L) (X : Chain.Space L) :
    ringShift (a+b) X = ringShift a (ringShift b X) := RingShift.act_add a b X

theorem ringShift_trace (a : Fin L) (X : Chain.Space L) :
    (ringShift a X).trace = X.trace := by
  have h := ((ringShift_graph a X).tau_eq (car_chain L) (car a)).symm
  rw [tau,tau] at h
  exact (div_left_inj₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).mp h

theorem ringShift_exp (a : Fin L) (X : Chain.Space L) :
    ringShift a (NormedSpace.exp X) = NormedSpace.exp (ringShift a X) :=
  image_eq (ringShift_graph a X).exp

end Hubbard.Line
