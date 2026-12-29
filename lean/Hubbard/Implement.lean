module

public import Hubbard.Fock
public import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Unitary implementation of the Shiba transformation

A single Majorana reflection exchanges one annihilator with its adjoint and
negates all the other modes. Two such reflections isolate a local sign flip.
Their product gives global parity, which removes the unwanted signs.
-/

@[expose] public section

noncomputable section
namespace Hubbard.CAR

open Spin Unitary

variable {ι A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {c : ι → Spin → A}

private lemma nil (h : CAR c) (x : ι) (s : Spin) : c x s * c x s = 0 := by
  calc _ = (1/2 : ℂ) • (c x s * c x s + c x s * c x s) := by module
    _ = 0 := by rw [show c x s * c x s + c x s * c x s = 0 from h.aa .., smul_zero]

/-- One mode is exchanged with its adjoint, with a selectable sign. -/
private lemma mirror (h : CAR c) (x : ι) (s : Spin) (neg : Bool) :
    ∃ u : unitary A,
      conjStarAlgAut ℂ A u (c x s) = (if neg then -star (c x s) else star (c x s)) ∧
      ∀ y t, y ≠ x ∨ t ≠ s → conjStarAlgAut ℂ A u (c y t) = -c y t := by
  let a := c x s
  let m := if neg then a - star a else a + star a
  have hn : a * a = 0 := h.nil x s
  have hn' : star a * star a = 0 := by simpa using congrArg star hn
  have ha : a * star a + star a * a = 1 := h.diag x s
  have hu : m ∈ unitary A := by
    rw [Unitary.mem_iff]
    unfold m
    cases neg <;>
      simp [star_sub, star_add, mul_add, add_mul, mul_sub, sub_mul, hn, hn', ha, add_comm]
  let u : unitary A := ⟨m, hu⟩
  have eq (b d : A) (he : m * b = d * m) : conjStarAlgAut ℂ A u b = d := by
    change m * b * star m = d
    rw [he, mul_assoc, mul_star_self_of_mem hu, mul_one]
  refine ⟨u, eq _ _ ?_, fun y t hne => eq _ _ ?_⟩
  · change m * a = (if neg then -star a else star a) * m
    unfold m
    cases neg <;> simp [add_mul, mul_add, sub_mul, mul_sub, hn, hn']
  · have h₁ : a * c y t = -(c y t * a) := eq_neg_of_add_eq_zero_left (h.aa x s y t)
    have h₂ : star a * c y t = -(c y t * star a) :=
      eq_neg_of_add_eq_zero_right (h.off y t x s hne)
    unfold m
    cases neg <;> simp [add_mul, mul_add, sub_mul, mul_sub, h₁, h₂]

private lemma mode_sign (h : CAR c) (x : ι) (s : Spin) :
    ∃ u : unitary A, conjStarAlgAut ℂ A u (c x s) = -c x s ∧
      ∀ y t, y ≠ x ∨ t ≠ s → conjStarAlgAut ℂ A u (c y t) = c y t := by
  obtain ⟨u, hu, hu'⟩ := h.mirror x s false
  obtain ⟨v, hv, hv'⟩ := h.mirror x s true
  simp only [Bool.false_eq_true, ite_false, ite_true] at hu hv
  refine ⟨v * u, ?_, fun y t hne => ?_⟩
  · rw [conjStarAlgAut_mul_apply, hu, map_star, hv, star_neg, star_star]
  · rw [conjStarAlgAut_mul_apply, hu' y t hne, map_neg, hv' y t hne, neg_neg]

variable [Fintype ι]

/-- Fermion parity, constructed without choosing a Fock basis. -/
theorem parity_unitary (h : CAR c) :
    ∃ u : unitary A, ∀ y t, conjStarAlgAut ℂ A u (c y t) = -c y t := by
  classical
  have aux (S : Finset (ι × Spin)) :
      ∃ u : unitary A, ∀ y t, conjStarAlgAut ℂ A u (c y t) =
        if (y, t) ∈ S then -c y t else c y t := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, fun y t => by simp⟩
    | @insert i S hi ih =>
      obtain ⟨x,s⟩ := i
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv, hv'⟩ := h.mode_sign x s
      refine ⟨u * v, fun y t => ?_⟩
      rw [conjStarAlgAut_mul_apply]
      by_cases he : (y,t) = (x,s)
      · cases he
        rw [hv, map_neg, hu]
        simp [hi]
      · have hn : y ≠ x ∨ t ≠ s := not_and_or.mp fun hh => he (Prod.ext hh.1 hh.2)
        rw [hv' y t hn, hu]
        simp only [Finset.mem_insert, or_iff_right he]
  simpa only [Finset.mem_univ, ite_true] using aux Finset.univ

/-- The substitution on the generators is inner for every finite CAR family. -/
theorem shiba_unitary (h : CAR c) (p : ι → Bool) :
    ∃ u : unitary A, ∀ y t, conjStarAlgAut ℂ A u (c y t) = Hubbard.shiba c p y t := by
  classical
  obtain ⟨v, hv⟩ := h.parity_unitary
  have aux (S : Finset ι) :
      ∃ u : unitary A, (∀ y, conjStarAlgAut ℂ A u (c y up) = c y up) ∧
        ∀ y, conjStarAlgAut ℂ A u (c y down) =
          if y ∈ S then Hubbard.shiba c p y down else c y down := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, fun y => by simp, fun y => by simp⟩
    | @insert x S hx ih =>
      obtain ⟨u, hu, hd⟩ := ih
      obtain ⟨w, hw, hw'⟩ := h.mirror x down (!p x)
      refine ⟨u * (w * v), fun y => ?_, fun y => ?_⟩
      · rw [conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply, hv, map_neg,
          hw' y up (.inr (by decide)), neg_neg, hu]
      · rw [conjStarAlgAut_mul_apply, conjStarAlgAut_mul_apply, hv, map_neg]
        by_cases he : y = x
        · subst y
          rw [hw]
          cases hp : p x <;>
            simp only [hp, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true,
              ite_false, map_neg, map_star, hd, hx, Finset.mem_insert_self, Hubbard.shiba, neg_neg]
        · rw [hw' y down (.inl he), neg_neg, hd]
          simp only [Finset.mem_insert, or_iff_right he]
  obtain ⟨u, hu, hd⟩ := aux Finset.univ
  refine ⟨u, fun y t => ?_⟩
  cases t
  · exact hu y
  · simpa only [Finset.mem_univ, ite_true] using hd y

/-- A single unitary works for all parameters, all sites and all bonds. -/
theorem shiba_conjugacy (hc : CAR c) (p : ι → Bool) (bonds : Finset (ι × ι))
    (hb : ∀ e ∈ bonds, p e.1 ≠ p e.2) :
    ∃ u : unitary A,
      (∀ U μ h, conjStarAlgAut ℂ A u (hamiltonian c Finset.univ bonds U μ h) =
        hamiltonian c Finset.univ bonds (-U) h μ) ∧
      (∀ x, conjStarAlgAut ℂ A u (spinZ c x) = charge c x) ∧
      (∀ x, conjStarAlgAut ℂ A u (charge c x) = spinZ c x) ∧
      (∀ e ∈ bonds, conjStarAlgAut ℂ A u (spinCurrent c e.1 e.2) = chargeCurrent c e.1 e.2) := by
  obtain ⟨u, hu⟩ := hc.shiba_unitary p
  refine ⟨u, fun U μ h => ?_, fun x => ?_, fun x => ?_, fun e he => ?_⟩
  · rw [← hamiltonian_shiba c p hc _ _ hb U μ h]
    simp only [hamiltonian, bond, interaction, spinZ, charge, num, hop, map_sum, map_add,
      map_sub, map_smul, map_mul, map_neg, map_one, map_star, hu]
  · rw [← spinZ_shiba c p hc x]
    simp only [spinZ, num, hop, map_smul, map_sub, map_mul, map_star, hu]
  · rw [← charge_shiba c p hc x]
    simp only [charge, num, hop, map_smul, map_add, map_sub, map_mul, map_one, map_star, hu]
  · rw [← current_shiba c p hc (hb e he)]
    simp only [spinCurrent, flux, hop, map_sub, map_smul, map_mul, map_star, hu]

end Hubbard.CAR
