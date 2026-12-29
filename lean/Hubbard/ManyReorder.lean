module

public import Hubbard.LineManyBlock
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Permuting separated factors around the special group
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Many
variable {m : ℕ}

def splitAt (g : ℕ) (_hg : g ≤ m) (i : Fin m) : Fin m :=
  if h : i.val < g then i else ⟨m-1+g-i.val,by omega⟩

theorem splitAt_twice (g : ℕ) (hg : g ≤ m) (i : Fin m) :
    splitAt g hg (splitAt g hg i) = i := by
  apply Fin.ext
  unfold splitAt
  split_ifs <;> (try simp only [Fin.lt_def, Fin.val_mk] at *) <;> omega

def splitOrder (g : ℕ) (hg : g ≤ m) : Equiv.Perm (Fin m) :=
  ⟨splitAt g hg,splitAt g hg,splitAt_twice g hg,splitAt_twice g hg⟩

theorem splitOrder_left (g : ℕ) (hg : g ≤ m) (i : Fin m) (hi : i.val < g) :
    splitOrder g hg i = i := by
  change splitAt g hg i = i
  rw [splitAt,dif_pos hi]

theorem splitOrder_right (g : ℕ) (hg : g ≤ m) (i : Fin m) (hi : g ≤ i.val) :
    g ≤ (splitOrder g hg i).val := by
  change g ≤ (splitAt g hg i).val
  unfold splitAt
  split <;> (try simp only [Fin.val_mk] at *) <;> omega

theorem splitOrder_inc (g : ℕ) (hg : g ≤ m) (i j : Fin m) (hij : i < j) (hi : i.val < g) :
    splitOrder g hg i < splitOrder g hg j := by
  rw [splitOrder_left g hg i hi]
  rcases lt_or_ge j.val g with h | h
  · rwa [splitOrder_left g hg j h]
  · have := splitOrder_right g hg j h
    omega

theorem splitOrder_dec (g : ℕ) (hg : g ≤ m) (i j : Fin m) (hij : i < j) (hi : g ≤ i.val) :
    splitOrder g hg j < splitOrder g hg i := by
  change splitAt g hg j < splitAt g hg i
  unfold splitAt
  split_ifs <;> (try simp only [Fin.lt_def, Fin.val_mk] at *) <;> omega

theorem mul_prod_reorder (A : ChainAlg) (X : Fin m → ChainAlg) (e : Equiv.Perm (Fin m))
    (h : ∀ i j, i ≠ j → Commute (X i) (X j)) (ha : ∀ i, Commute A (X i)) :
    A * (List.ofFn X).prod = (List.ofFn (fun i => X (e i))).prod * A := by
  have hA : Commute A (List.ofFn X).prod := by
    apply Commute.list_prod_right
    intro Y hY
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hY
    exact ha i
  have hX : (List.ofFn X).Pairwise Commute := by
    apply List.pairwise_of_forall_mem_list
    intro Y hY Z hZ
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hY
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hZ
    by_cases hij : i = j
    · rw [hij]
    · exact h i j hij
  rw [hA.eq,(e.ofFn_comp_perm X).symm.prod_eq' hX]
  rfl

end Hubbard.Line.Many
