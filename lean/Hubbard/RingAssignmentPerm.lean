module

public import Hubbard.RingAssignment
public import Hubbard.RingPlaceSum

/-!
# Ordering the block labels and vanishing in odd degree

Relabelling the blocks permutes the valid assignments. For each ordering
permutation the same ordered sum is obtained, including when a distinguished
block is summed over jointly with the labels. Removing any admissible block
preserves the parity of the remaining total degree.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Line.RingAssignment
open Finset Cumulant

variable {k p : ℕ}

theorem fiber_perm (σ : Equiv.Perm (Fin p)) (g : Fin k → Fin p) (b : Fin p) :
    fiber (σ.symm ∘ g) b = fiber g (σ b) := by
  ext i
  rw [mem_fiber,Function.comp_apply,Equiv.symm_apply_eq,mem_fiber]

theorem mem_good_perm (d : Fin k → ℕ) (σ : Equiv.Perm (Fin p)) (g : Fin k → Fin p) :
    σ.symm ∘ g ∈ good d p ↔ g ∈ good d p := by
  simp only [mem_good,fiber_perm]
  constructor
  · intro h b
    simpa using h (σ.symm b)
  · exact fun h b => h (σ b)

open Classical in
/-- Every weight invariant under permutations of block labels can be
summed directly over assignments ordered within each row. -/
theorem sum_orders (row d : Fin k → ℕ) (p : ℕ) (V : (Fin k → Fin p) → ℂ)
    (hV : ∀ (σ : Equiv.Perm (Fin p)) (g : Fin k → Fin p), V (σ.symm ∘ g) = V g) :
    ∑ g ∈ good d p, RingPlace.orders row g * V g =
      (p.factorial:ℂ) * ∑ g ∈ good d p with RingPlace.Ordered row g, V g := by
  have h (σ : Equiv.Perm (Fin p)) :
      (∑ g ∈ good d p, if RingPlace.Ordered row (σ.symm ∘ g) then V g else 0) =
        ∑ g ∈ good d p with RingPlace.Ordered row g, V g := by
    rw [sum_filter]
    let e : Equiv.Perm (Fin k → Fin p) := Equiv.piCongrRight (fun _ => σ.symm)
    refine sum_equiv e (fun g => (mem_good_perm d σ g).symm) (fun g _ => ?_)
    change _ = if RingPlace.Ordered row (σ.symm ∘ g) then V (σ.symm ∘ g) else 0
    rw [hV]
  simp only [RingPlace.orders,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm,sum_congr rfl (fun σ _ => h σ),sum_const,card_univ,Fintype.card_perm,
    Fintype.card_fin,nsmul_eq_mul]

open Classical in
theorem sum_orders_prod (row d : Fin k → ℕ) (p : ℕ) (F : Finset (Fin k) → ℂ) :
    ∑ g ∈ good d p, RingPlace.orders row g * ∏ b, F (fiber g b) =
      (p.factorial:ℂ) * ∑ g ∈ good d p with RingPlace.Ordered row g, ∏ b, F (fiber g b) := by
  refine sum_orders row d p (fun g => ∏ b, F (fiber g b)) ?_
  intro σ g
  simp only [fiber_perm]
  exact Equiv.prod_comp σ (fun b => F (fiber g b))

open Classical in
theorem sum_orders_marked (row d : Fin k → ℕ) (p : ℕ) (F G : Finset (Fin k) → ℂ) :
    ∑ g ∈ good d p, RingPlace.orders row g *
        (∑ b, G (fiber g b) * ∏ j ∈ univ.erase b, F (fiber g j)) =
      (p.factorial:ℂ) * ∑ g ∈ good d p with RingPlace.Ordered row g,
        ∑ b, G (fiber g b) * ∏ j ∈ univ.erase b, F (fiber g j) := by
  refine sum_orders row d p
    (fun g => ∑ b, G (fiber g b) * ∏ j ∈ univ.erase b, F (fiber g j)) ?_
  intro σ g
  simp only [fiber_perm]
  refine sum_equiv σ (by simp) fun b _ => ?_
  exact congrArg (G (fiber g (σ b)) * ·) (prod_equiv σ (by simp) (fun _ _ => rfl))

variable {A : Type*} [NormedRing A] (φ : A → ℂ) (X : Fin k → A)
  (d : Fin k → ℕ) (hd : ∀ i, 0 < d i)

theorem odd_complement {s t : Finset (Fin k)} (ho : Odd (∑ i ∈ s, d i))
    (ht : t ∈ blocks d s) : Odd (∑ i ∈ s \ t, d i) := by
  obtain ⟨hts,hw⟩ := mem_blocks.mp ht
  have h := sum_sdiff (f := d) hts
  rw [Nat.odd_iff] at ho ⊢
  omega

include hd

theorem leading_odd_subset (s : Finset (Fin k)) (ho : Odd (∑ i ∈ s, d i)) :
    Leading φ X d s = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · rw [sum_empty] at ho
      exact (Nat.not_odd_zero ho).elim
    rw [leading_first φ X hd hs]
    refine sum_eq_zero fun t ht => ?_
    obtain ⟨hts,hw⟩ := mem_blocks.mp ht
    have hn : t.Nonempty := nonempty_iff_ne_empty.mpr (by
      rintro rfl
      rw [sum_empty] at hw
      contradiction)
    rw [ih _ (sdiff_ssubset hts hn) (odd_complement d ho ht),mul_zero]

theorem leading_odd (ho : Odd (∑ i, d i)) : Leading φ X d univ = 0 :=
  leading_odd_subset φ X d hd univ ho

theorem leadingCurrent_odd (ho : Odd (∑ i, d i)) (J : A) :
    LeadingCurrent φ J X d = 0 := by
  unfold LeadingCurrent
  refine sum_eq_zero fun t ht => ?_
  rw [leading_odd_subset φ X d hd _ (odd_complement d ho ht),mul_zero]

end Hubbard.Line.RingAssignment
