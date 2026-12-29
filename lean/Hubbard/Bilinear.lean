module

public import Hubbard.Continuity
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.NoncommRing

/-!
# Bilinear CAR commutators

The local current identities in the Hubbard argument reduce to commutators of
fermion bilinears. This file proves that reduction once for an arbitrary CAR
family. The formulas are then available for finite-chain boundary and current
calculations without introducing a matrix-basis assumption.
-/

@[expose] public section
noncomputable section
namespace Hubbard
open Spin
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
variable {c : ι → Spin → A}
namespace CAR

private lemma comm_mul' (u v w : A) : ⁅u, v * w⁆ = ⁅u, v⁆ * w + v * ⁅u, w⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

private lemma comm_odd' (u v w : A) : ⁅u * v, w⁆ = u * anti v w - anti w u * v := by
  simp only [Ring.lie_def, anti]
  noncomm_ring

/-- A hopping bilinear against a creation operator. -/
lemma hop_create [DecidableEq ι] (h : CAR c) (x y z : ι) (s t : Spin) :
    ⁅hop c x y s, star (c z t)⁆ =
      if y = z ∧ s = t then star (c x s) else 0 := by
  unfold hop
  rw [comm_odd']
  by_cases he : y = z ∧ s = t
  · obtain ⟨rfl, rfl⟩ := he
    simp [h.diag, h.cc]
  · rw [h.off y s z t (not_and_or.mp he), mul_zero, h.cc, zero_mul, sub_zero]
    simp [he]

/-- A hopping bilinear against an annihilation operator. -/
lemma hop_annihilate [DecidableEq ι] (h : CAR c) (x y z : ι) (s t : Spin) :
    ⁅hop c x y s, c z t⁆ =
      if x = z ∧ s = t then -c y s else 0 := by
  unfold hop
  rw [comm_odd']
  by_cases he : x = z ∧ s = t
  · obtain ⟨rfl, rfl⟩ := he
    simp [h.diag, h.aa]
  · have hne : z ≠ x ∨ t ≠ s := by
      rcases not_and_or.mp he with hx | hs
      · exact Or.inl (Ne.symm hx)
      · exact Or.inr (Ne.symm hs)
    rw [h.aa, h.off z t x s hne, zero_mul, mul_zero, sub_zero]
    simp [he]

/-- The standard one-particle commutator of two fermion bilinears. -/
lemma hop_hop [DecidableEq ι] (h : CAR c) (x y z w : ι) (s t : Spin) :
    ⁅hop c x y s, hop c z w t⁆ =
      (if y = z ∧ s = t then hop c x w s else 0) -
      (if x = w ∧ s = t then hop c z y t else 0) := by
  unfold hop
  rw [comm_mul']
  change (⁅hop c x y s, star (c z t)⁆ * c w t +
      star (c z t) * ⁅hop c x y s, c w t⁆) = _
  rw [hop_create h x y z s t, hop_annihilate h x y w s t]
  split_ifs <;> simp_all [hop] <;> noncomm_ring

end CAR
end Hubbard
