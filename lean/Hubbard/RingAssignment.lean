module

public import Hubbard.RingAssignmentOrder

/-!
# Labelled block formulae for the leading terms

Distinguishing the block containing the least position recovers the
ordinary recursion. Distinguishing the block carrying the left current
recovers the current recursion. Both choices give the same factorial
from summing over block labels.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.RingAssignment
open Finset Cumulant

variable {k p : ℕ} {d : Fin k → ℕ} {s : Finset (Fin k)} {B : Finset (Fin p)}

def mass (F : Finset (Fin k) → ℂ) (d : Fin k → ℕ) (s : Finset (Fin k)) (B : Finset (Fin p)) :=
  ∑ g ∈ assignments d s B, ∏ b ∈ B, F (part g b)

def marked (F G : Finset (Fin k) → ℂ) (d : Fin k → ℕ) (s : Finset (Fin k))
    (B : Finset (Fin p)) :=
  ∑ g ∈ assignments d s B, ∑ b ∈ B, G (part g b) * ∏ u ∈ B.erase b, F (part g u)

theorem mass_at (F : Finset (Fin k) → ℂ) {a : Fin k} (ha : a ∈ s) :
    mass F d s B = marked F (fun t => if a ∈ t then F t else 0) d s B := by
  dsimp only [mass,marked]
  refine sum_congr rfl fun g hg => ?_
  obtain ⟨hdom,hran,_⟩ := mem_assignments.mp hg
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists.mp
    (show g a ≠ none from fun h => (hdom a).mp h ha)
  have hB := hran a b hb.symm
  have h₁ := mem_part.mpr hb.symm
  rw [sum_eq_single_of_mem b hB,ite_eq_left h₁]
  · exact (mul_prod_erase B (fun u => F (part g u)) hB).symm
  · intro u _ hu
    have h : a ∉ part g u := fun h => hu (Option.some.inj ((mem_part.mp h).symm.trans hb.symm))
    rw [ite_eq_right h,zero_mul]

theorem marked_split (F G : Finset (Fin k) → ℂ) :
    marked F G d s B = ∑ b ∈ B, ∑ t ∈ blocks d s, G t * mass F d (s \ t) (B.erase b) := by
  rw [marked,sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have h (g) (hg : g ∈ assignments d s B) : part g b ∈ blocks d s := part_mem hg hb
  rw [← sum_fiberwise_of_maps_to h]
  exact sum_congr rfl fun _ ht => sum_fix_part ht hb F G

theorem complement_degree (hdeg : ∑ i ∈ s, d i = 2 * B.card)
    {b : Fin p} (hb : b ∈ B) {t : Finset (Fin k)} (ht : t ∈ blocks d s) :
    ∑ i ∈ s \ t, d i = 2 * (B.erase b).card := by
  obtain ⟨hts,hwt⟩ := mem_blocks.mp ht
  have := sum_sdiff (f := d) hts
  have := card_erase_add_one hb
  omega

/-- Sum over the possible labels of a distinguished block. The hypothesis
is the induction identity on the complementary positions and labels. -/
theorem marked_factorial (F G H : Finset (Fin k) → ℂ)
    (hdeg : ∑ i ∈ s, d i = 2 * B.card)
    (h : ∀ b ∈ B, ∀ t ∈ blocks d s,
      mass F d (s \ t) (B.erase b) = ((B.erase b).card.factorial:ℂ) * H (s \ t)) :
    marked F G d s B = (B.card.factorial:ℂ) * ∑ t ∈ blocks d s, G t * H (s \ t) := by
  rw [marked_split]
  rcases B.eq_empty_or_nonempty with rfl|hB
  · have he : blocks d s = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      obtain ⟨hts,hwt⟩ := mem_blocks.mp ht
      have := sum_le_sum_of_subset (f := d) hts
      rw [card_empty,mul_zero] at hdeg
      omega
    simp [he]
  have he (b) (hb : b ∈ B) :
      (∑ t ∈ blocks d s, G t * mass F d (s \ t) (B.erase b)) =
        ((B.card-1).factorial:ℂ) * ∑ t ∈ blocks d s, G t * H (s \ t) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [h b hb t ht,card_erase_of_mem hb,mul_left_comm]
  have hf : B.card * (B.card-1).factorial = B.card.factorial := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hB).ne'
    rw [hm,Nat.succ_sub_one,Nat.factorial_succ]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,← mul_assoc,← Nat.cast_mul,hf]

variable {A : Type*} [NormedRing A] (φ : A → ℂ) (X : Fin k → A)

/-- The assignment formula for a subword with any finite set of labels. -/
theorem mass_leading (hd : ∀ i, 0 < d i) (hdeg : ∑ i ∈ s, d i = 2 * B.card) :
    mass (fun t => φ (word X t)) d s B = (B.card.factorial:ℂ) * Leading φ X d s := by
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [sum_empty] at hdeg
      have hB : B = ∅ := card_eq_zero.mp (by omega)
      simp [hB,mass,assignments_empty]
    let F := fun t => φ (word X t)
    let G := fun t => if s.min' hs ∈ t then F t else 0
    rw [mass_at _ (min'_mem s hs)]
    refine (marked_factorial F G (Leading φ X d) hdeg ?_).trans
      (congrArg ((B.card.factorial:ℂ) * ·) (leading_first φ X hd hs).symm)
    intro b hb t ht
    obtain ⟨hts,hwt⟩ := mem_blocks.mp ht
    have hne : t.Nonempty := nonempty_iff_ne_empty.mpr (by
      rintro rfl
      rw [sum_empty] at hwt
      contradiction)
    exact ih _ (sdiff_ssubset hts hne) (complement_degree hdeg hb ht)

/-- Labelling all degree-two blocks multiplies the ordinary leading term
by `p!`. The empty assignment contributes one. -/
theorem factorial_leading (d : Fin k → ℕ) (hd : ∀ i, 0 < d i)
    (hdeg : ∑ i, d i = 2*p) :
    (p.factorial:ℂ) * Leading φ X d univ =
      ∑ g ∈ good d p, ∏ b, φ (word X (fiber g b)) := by
  have h : ∑ i, d i = 2 * (univ : Finset (Fin p)).card := by simpa using hdeg
  rw [sum_good d p (fun f => ∏ b, φ (word X (f b)))]
  simpa only [mass,card_univ,Fintype.card_fin] using (mass_leading φ X hd h).symm

/-- Sum over the distinguished label carrying the current on the left.
There is no centring condition on the current or the other factors. -/
theorem factorial_leadingCurrent (d : Fin k → ℕ) (hd : ∀ i, 0 < d i)
    (hdeg : ∑ i, d i = 2*p) (J : A) :
    (p.factorial:ℂ) * LeadingCurrent φ J X d =
      ∑ g ∈ good d p, ∑ b, φ (J * word X (fiber g b)) *
        ∏ u ∈ univ.erase b, φ (word X (fiber g u)) := by
  have h : ∑ i, d i = 2 * (univ : Finset (Fin p)).card := by simpa using hdeg
  have he := marked_factorial (fun t => φ (word X t)) (fun t => φ (J * word X t))
    (Leading φ X d) h (fun _ hb _ ht => mass_leading φ X hd (complement_degree h hb ht))
  rw [sum_good d p (fun f => ∑ b, φ (J * word X (f b)) *
    ∏ u ∈ univ.erase b, φ (word X (f u)))]
  simpa only [marked,card_univ,Fintype.card_fin,blocks,LeadingCurrent] using he.symm

end Hubbard.Line.RingAssignment
