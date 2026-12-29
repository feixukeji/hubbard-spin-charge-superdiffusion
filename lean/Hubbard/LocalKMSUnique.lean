module

public import Hubbard.BoxCore
public import Hubbard.CARTrace
public import Hubbard.FockGeneration
public import Hubbard.FiniteKMSUnique
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Trace and KMS uniqueness on a finite CAR subalgebra

The ambient matrix algebra may contain many sites outside the prescribed
support. We match the supported generators with their own full Fock algebra.
Faithfulness of the common CAR trace identifies products in both directions.
The KMS identity is untwisted inside the support, so no cyclicity involving
an exterior observable is needed.
-/

@[expose] public section
noncomputable section

open NormedSpace
namespace Hubbard
open Fock

namespace CARTrace

variable {ι N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
  {c : ι → Spin → Matrix N N ℂ} {S : Set ι} {L : ℕ}

private abbrev Rel (c : ι → Spin → Matrix N N ℂ) (e : Fin L ↪ ι)
    (A : Chain.Space L) (X : Matrix N N ℂ) :=
  Matches annihilator (fun i => c (e i)) Set.univ A X

omit [Nonempty N] in
private theorem rel_left (e : Fin L ↪ ι) (he : ∀ i, e i ∈ S) (A : Chain.Space L) :
    ∃ X ∈ alg c S, Rel c e A X := by
  have ha : A ∈ alg (annihilator (L := L)) Set.univ := by rw [full_car]; trivial
  unfold alg at ha
  induction ha using StarAlgebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, _, s, rfl⟩ := h
    exact ⟨_, gen_mem (he i) s, Matches.gen (Set.mem_univ _) s⟩
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_, (alg c S).smul_mem (one_mem _) z, Matches.one.smul z⟩
  | add _ _ _ _ h k =>
    obtain ⟨X, hx, hr⟩ := h
    obtain ⟨Y, hy, hs⟩ := k
    exact ⟨_, add_mem hx hy, hr.add hs⟩
  | mul _ _ _ _ h k =>
    obtain ⟨X, hx, hr⟩ := h
    obtain ⟨Y, hy, hs⟩ := k
    exact ⟨_, mul_mem hx hy, hr.mul hs⟩
  | star _ _ h =>
    obtain ⟨X, hx, hr⟩ := h
    exact ⟨_, star_mem hx, hr.star⟩

omit [Nonempty N] in
private theorem rel_right (e : Fin L ↪ ι) (he : ∀ i ∈ S, ∃ j, e j = i)
    {X : Matrix N N ℂ} (hx : X ∈ alg c S) : ∃ A, Rel c e A X := by
  unfold alg at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨i, hi, s, rfl⟩ := h
    obtain ⟨j, rfl⟩ := he i hi
    exact ⟨_, Matches.gen (Set.mem_univ j) s⟩
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact ⟨_, Matches.one.smul z⟩
  | add _ _ _ _ h k =>
    obtain ⟨A, ha⟩ := h
    obtain ⟨B, hb⟩ := k
    exact ⟨_, ha.add hb⟩
  | mul _ _ _ _ h k =>
    obtain ⟨A, ha⟩ := h
    obtain ⟨B, hb⟩ := k
    exact ⟨_, ha.mul hb⟩
  | star _ _ h =>
    obtain ⟨A, ha⟩ := h
    exact ⟨_, ha.star⟩

/-- A local CAR algebra of finite support is exactly one copy of the full
matrix algebra for the indicated modes, with the same normalized trace. -/
theorem local_fock_map (hc : CAR c) (hS : S.Finite) :
    ∃ L : ℕ, ∃ F : Chain.Space L →ₗ[ℂ] Matrix N N ℂ,
      (∀ A, F A ∈ alg c S) ∧ (∀ X ∈ alg c S, ∃ A, F A = X) ∧
      F 1 = 1 ∧ (∀ A B, F (A * B) = F A * F B) ∧
      (∀ A, tau A = tau (F A)) := by
  let _ := hS.fintype
  let L := Fintype.card S
  let u : Fin L ≃ S := (Fintype.equivFin S).symm
  let e : Fin L ↪ ι := u.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))
  have he (i : Fin L) : e i ∈ S := (u i).property
  have he' (i : ι) (hi : i ∈ S) : ∃ j, e j = i :=
    ⟨u.symm ⟨i,hi⟩, congrArg Subtype.val (u.apply_symm_apply ⟨i,hi⟩)⟩
  choose G hG hR using rel_left (c := c) e he
  have uniq (A : Chain.Space L) {X : Matrix N N ℂ} (h : Rel c e A X) : G A = X :=
    (hR A).unique_right h (car_chain _) (hc.reindex e)
  let F : Chain.Space L →ₗ[ℂ] Matrix N N ℂ :=
    { toFun := G
      map_add' := fun A B => uniq _ ((hR A).add (hR B))
      map_smul' := fun z A => uniq _ ((hR A).smul z) }
  refine ⟨L, F, hG, ?_, uniq _ Matches.one, fun A B => uniq _ ((hR A).mul (hR B)),
    fun A => (hR A).tau_eq (car_chain _) (hc.reindex e)⟩
  intro X hx
  obtain ⟨A,ha⟩ := rel_right e he' hx
  exact ⟨A, uniq _ ha⟩

theorem local_trace_unique (hc : CAR c) (hS : S.Finite)
    (f : Matrix N N ℂ →ₗ[ℂ] ℂ)
    (hf : ∀ A ∈ alg c S, ∀ B ∈ alg c S, f (A*B) = f (B*A))
    {X : Matrix N N ℂ} (hx : X ∈ alg c S) : f X = tau X * f 1 := by
  obtain ⟨L,F,hm,hs,ho,hp,ht⟩ := local_fock_map hc hS
  obtain ⟨A,rfl⟩ := hs X hx
  have hcyc (U V : Chain.Space L) : (f.comp F) (U*V) = (f.comp F) (V*U) := by
    simp only [LinearMap.comp_apply, hp, hf _ (hm U) _ (hm V)]
  have hh := trace_unique (f.comp F) hcyc A
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ho, ht, mul_comm] at hh
  exact hh


/-- The local KMS relation pins down the functional on all supported
observables, even if the functional is arbitrary on the exterior. -/
theorem local_gibbs_unique (hc : CAR c) (hS : S.Finite)
    {β : ℝ} {K : Matrix N N ℂ} (f : Matrix N N ℂ →ₗ[ℂ] ℂ)
    (hk : K ∈ alg c S) (hK : star K = K)
    (hf : ∀ A ∈ alg c S, ∀ B ∈ alg c S,
      f (A*B) = f (B * Thermal.imaginaryEvolve β K A))
    {X : Matrix N N ℂ} (hx : X ∈ alg c S) :
    f X = Thermal.gibbs β K X * f 1 := by
  let W := Thermal.boltzmann β K
  let V := exp ((β : ℂ) • K)
  have hw : W ∈ alg c S := exp_mem ((alg c S).smul_mem hk _)
  have hv : V ∈ alg c S := exp_mem ((alg c S).smul_mem hk _)
  have hwv : W*V = 1 := Thermal.exp_neg_beta_inverse _ _
  have hvw : V*W = 1 := Thermal.exp_beta_inverse _ _
  let g : Matrix N N ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun Y => f (Y*V)
      map_add' := fun A B => by rw [add_mul, map_add]
      map_smul' := fun z A => by rw [smul_mul_assoc, map_smul, RingHom.id_apply] }
  have hg (A : Matrix N N ℂ) (ha : A ∈ alg c S) (B : Matrix N N ℂ) (hb : B ∈ alg c S) :
      g (A*B) = g (B*A) := by
    change f (A*B*V) = f (B*A*V)
    rw [mul_assoc, hf A ha _ (mul_mem hb hv)]
    change f (B*V*(W*A*V)) = _
    rw [← mul_assoc, ← mul_assoc, mul_assoc B V W, hvw, mul_one]
  have h (A : Matrix N N ℂ) (ha : A ∈ alg c S) : f A = tau (W*A) * g 1 := by
    have he := local_trace_unique hc hS g hg (mul_mem ha hw)
    rw [tau, Matrix.trace_mul_comm] at he
    change f (A*W*V) = tau (W*A) * g 1 at he
    rwa [mul_assoc, hwv, mul_one] at he
  have hne : tau W ≠ 0 := div_ne_zero (Thermal.partition_ne_zero hK β)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [h X hx, h 1 (one_mem _), mul_one]
  change _ = ((W*X).trace / W.trace) * _
  rw [← tau_ratio, ← mul_assoc, div_mul_cancel₀ _ hne]

end CARTrace

namespace Line
open CARTrace

variable {n : ℕ} {I : Set ℤ} {β : ℝ} {K : Mat n}

theorem supp_trace_unique (f : Mat n →ₗ[ℂ] ℂ)
    (hf : ∀ A ∈ supp n I, ∀ B ∈ supp n I, f (A*B) = f (B*A))
    {X : Mat n} (hx : X ∈ supp n I) : f X = tau X * f 1 :=
  local_trace_unique (car_chain _) (Set.toFinite _) f hf hx

theorem supp_gibbs_unique (f : Mat n →ₗ[ℂ] ℂ)
    (hk : K ∈ supp n I) (hK : star K = K)
    (hf : ∀ A ∈ supp n I, ∀ B ∈ supp n I,
      f (A*B) = f (B * Thermal.imaginaryEvolve β K A))
    {X : Mat n} (hx : X ∈ supp n I) : f X = Thermal.gibbs β K X * f 1 :=
  local_gibbs_unique (car_chain _) (Set.toFinite _) f hk hK hf hx

/-- Imaginary-time conjugation stays inside the supporting subalgebra. -/
theorem imaginaryEvolve_mem (β : ℝ) (hk : K ∈ supp n I)
    {A : Mat n} (ha : A ∈ supp n I) :
    Thermal.imaginaryEvolve β K A ∈ supp n I :=
  mul_mem (mul_mem (supp_exp ((supp n I).smul_mem hk _)) ha)
    (supp_exp ((supp n I).smul_mem hk _))

theorem supp_trace_unique_subtype (f : ↥(supp n I) →ₗ[ℂ] ℂ)
    (hf : ∀ A B, f (A*B) = f (B*A)) (X : supp n I) : f X = tau X.val * f 1 := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend (p := (supp n I).toSubalgebra.toSubmodule) f
  have he (A : supp n I) : g A.val = f A := LinearMap.congr_fun hg A
  rw [← he, ← he]
  apply supp_trace_unique g _ X.property
  intro A ha B hb
  exact (he (⟨A,ha⟩ * ⟨B,hb⟩)).trans ((hf _ _).trans (he _).symm)

theorem supp_gibbs_unique_subtype (f : ↥(supp n I) →ₗ[ℂ] ℂ)
    (hk : K ∈ supp n I) (hK : star K = K)
    (hf : ∀ A B : supp n I, f (A*B) =
      f (B * ⟨Thermal.imaginaryEvolve β K A.val, imaginaryEvolve_mem β hk A.property⟩))
    (X : supp n I) : f X = Thermal.gibbs β K X.val * f 1 := by
  obtain ⟨g,hg⟩ := LinearMap.exists_extend (p := (supp n I).toSubalgebra.toSubmodule) f
  have he (A : supp n I) : g A.val = f A := LinearMap.congr_fun hg A
  rw [← he, ← he]
  apply supp_gibbs_unique (β := β) g hk hK _ X.property
  intro A ha B hb
  exact (he (⟨A,ha⟩ * ⟨B,hb⟩)).trans ((hf _ _).trans (he _).symm)

end Line
end Hubbard
