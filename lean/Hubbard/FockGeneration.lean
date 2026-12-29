module

public import Hubbard.CARTraceCore
public import Mathlib.Data.Matrix.Basis

/-!
# Generation of the full finite Fock matrix algebra

Compressing one empty mode at a time produces the vacuum projection.
Annihilation operators then generate the whole vacuum row of matrix units.
Products with its adjoint give arbitrary matrix units.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Fock

open CARTrace

variable {M : Type*} [Fintype M] [DecidableEq M] (r : M → ℕ)
  (S : StarSubalgebra ℂ (Op M)) (hl : ∀ i, lower r i ∈ S)

omit [Fintype M] [DecidableEq M] in
private theorem phase_self (i : M) (t : Finset M) : phase r i t * phase r i t = 1 := by
  unfold phase
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  unfold sign
  split <;> simp

include hl in
/-- Projection onto configurations in which all modes of `I` are empty. -/
theorem empty_modes_projection (I : Finset M) :
    ∃ P ∈ S, ∀ s t, P s t = if s = t ∧ Disjoint I t then 1 else 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨1, one_mem S, fun s t => by simp [Matrix.one_apply]⟩
  | insert i I _ ih =>
    obtain ⟨P,hP,h⟩ := ih
    refine ⟨P * lower r i * star (lower r i), mul_mem (mul_mem hP (hl i)) (star_mem (hl i)),
      fun s t => ?_⟩
    simp only [mul_raise, Finset.disjoint_insert_left]
    by_cases hi : i ∈ t
    · simp [hi]
    · rw [ite_eq_right hi, mul_lower, ite_eq_left (Finset.mem_insert_self ..),
        Finset.erase_insert hi, h]
      have he : phase r i (insert i t) = phase r i t := by
        simp [phase, Finset.prod_insert hi, sign]
      rw [he, mul_assoc, phase_self, mul_one]
      simp [hi]

include hl in
theorem vacuum_mem : Matrix.single (∅ : Finset M) ∅ (1 : ℂ) ∈ S := by
  obtain ⟨P, hP, h⟩ := empty_modes_projection r S hl Finset.univ
  suffices Matrix.single (∅ : Finset M) ∅ (1 : ℂ) = P by rwa [this]
  apply Matrix.ext
  intro s t
  rw [Matrix.single_apply, h]
  by_cases ht : t = ∅
  · subst t
    simp [eq_comm]
  · have hd : ¬ Disjoint Finset.univ t := by
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr ht
      exact fun hp => Finset.disjoint_left.mp hp (Finset.mem_univ i) hi
    simp [hd, Ne.symm ht]

include hl in
theorem vacuum_row_mem (t : Finset M) : Matrix.single (∅ : Finset M) t (1 : ℂ) ∈ S := by
  induction t using Finset.induction_on with
  | empty => exact vacuum_mem r S hl
  | insert i t hi ih =>
    have he : Matrix.single (∅ : Finset M) (insert i t) (1 : ℂ) =
        phase r i (insert i t) • (Matrix.single ∅ t (1 : ℂ) * lower r i) := by
      apply Matrix.ext
      intro u v
      rw [Matrix.smul_apply, smul_eq_mul, mul_lower, Matrix.single_apply, Matrix.single_apply]
      by_cases hv : v = insert i t
      · subst v
        by_cases hu : u = ∅ <;> simp [hi, hu, Ne.symm, phase_self]
      · by_cases hi' : i ∈ v
        · have hn : t ≠ v.erase i := fun h => hv (by rw [h, Finset.insert_erase hi'])
          simp [Ne.symm hv, hi', hn]
        · simp [Ne.symm hv, hi']
    rw [he]
    exact S.smul_mem (mul_mem ih (hl i)) _

include hl in
theorem matrix_unit_mem (s t : Finset M) (z : ℂ) : Matrix.single s t z ∈ S := by
  have hm := S.smul_mem (mul_mem (star_mem (vacuum_row_mem r S hl s))
    (vacuum_row_mem r S hl t)) z
  simpa [Matrix.star_eq_conjTranspose] using hm

include hl in
theorem generated_by_lower : S = ⊤ := by
  refine top_unique fun A _ => ?_
  rw [Matrix.matrix_eq_sum_single A]
  exact sum_mem fun s _ => sum_mem fun t _ => matrix_unit_mem r S hl s t _

/-- Finite-chain annihilators and their adjoints generate *all* matrices. -/
theorem full_car (L : ℕ) : alg (annihilator (L := L)) Set.univ = ⊤ :=
  generated_by_lower siteOrder _ fun i => gen_mem (Set.mem_univ i.1) i.2

end Hubbard.Fock
