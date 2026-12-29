module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Counting configurations with an anchor

Each block has at most three labelled coordinates. Fixing one coordinate
at zero makes the map from configurations and translations injective.
-/

@[expose] public section

namespace Hubbard.Line.Many

variable {l D : ℕ} {β : Type*} {s : Finset β} {m : Fin l → ℕ}
  {x : β → ∀ i, Fin (m i) → ℤ}

theorem many_card (hm : ∀ i, m i ≤ 3) (hx : Set.InjOn x s)
    (hb : ∀ b ∈ s, ∀ i j, (x b i j).natAbs ≤ D) :
    s.card ≤ (2*D+1)^(3*l) := by
  classical
  let t := Finset.Icc (-(D:ℤ)) (D:ℤ)
  let u := fun i => Fintype.piFinset (fun _ : Fin (m i) => t)
  have he : t.card = 2*D+1 := by unfold t; rw [Int.card_Icc]; omega
  have hU (i : Fin l) : (u i).card ≤ (2*D+1)^3 := by
    unfold u
    rw [Fintype.card_piFinset]
    simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ (by omega) (hm i)
  have h : Set.MapsTo x s (Fintype.piFinset u) := by
    intro b hbs
    apply Fintype.mem_piFinset.mpr
    intro i
    apply Fintype.mem_piFinset.mpr
    intro j
    exact Finset.mem_Icc.mpr (by have := hb b hbs i j; omega)
  refine (Finset.card_le_card_of_injOn x h hx).trans ?_
  rw [Fintype.card_piFinset]
  refine (Finset.prod_le_prod₀ (fun i _ => Nat.zero_le _) (fun i _ => hU i)).trans_eq ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]

theorem many_inj (hx : Set.InjOn x s) {i : Fin l} {j : Fin (m i)}
    (ha : ∀ b ∈ s, x b i j = 0) :
    Set.InjOn (fun q : β × ℤ => fun i j => x q.1 i j + q.2) (↑s ×ˢ Set.univ) := by
  rintro ⟨b,z⟩ ⟨hb,_⟩ ⟨c,w⟩ ⟨hc,_⟩ h
  have he : z = w := by
    simpa only [ha b hb,ha c hc,zero_add] using congrFun (congrFun h i) j
  subst w
  refine Prod.ext (hx hb hc ?_) rfl
  exact funext fun i => funext fun j => add_right_cancel (congrFun (congrFun h i) j)

end Hubbard.Line.Many
