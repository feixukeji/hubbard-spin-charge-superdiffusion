module

public import Hubbard.CubicSeparated
public import Mathlib.Data.Fintype.EquivFin

/-!
# Sorting the cubic insertion at an arbitrary current position

The permutation selects the order of the three new sites. The distinguished
coordinate of the next profile can be any new site or any old spin. The
bijection below sends that coordinate to none and numbers the other sites
from left to right, irrespective of the choice of current.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Cubic

variable {m g : ℕ} {d : ℝ}

abbrev InsertSites (m : ℕ) := Fin 3 ⊕ Fin m

def insertedRank (g : ℕ) (σ : TripleOrder) : InsertSites m → ℕ
  | .inl i => g + (σ.symm i).val
  | .inr i => if i.val < g then i.val else i.val + 3

def currentRank (g : ℕ) : Option (Fin m) → ℕ
  | none => g
  | some i => if i.val < g then i.val else i.val + 1

theorem insertedRank_le (hg : g ≤ m) (σ : TripleOrder) (i : InsertSites m) :
    insertedRank g σ i ≤ m + 2 := by
  cases i with
  | inl i => rw [insertedRank]; omega
  | inr i => rw [insertedRank]; split <;> omega

theorem insertedRank_injective (g : ℕ) (σ : TripleOrder) :
    Function.Injective (insertedRank (m := m) g σ) := by
  intro i j h
  cases i <;> cases j <;> simp only [insertedRank] at h
  · exact congrArg Sum.inl (σ.symm.injective (Fin.ext (Nat.add_left_cancel h)))
  · split at h <;> omega
  · split at h <;> omega
  · apply congrArg Sum.inr
    apply Fin.ext
    split_ifs at h <;> omega

theorem currentRank_le (hg : g ≤ m) (i : Option (Fin m)) : currentRank g i ≤ m := by
  cases i with
  | none => exact hg
  | some i => rw [currentRank]; split <;> omega

theorem currentRank_injective (g : ℕ) :
    Function.Injective (currentRank (m := m) g) := by
  intro i j h
  cases i <;> cases j <;> simp only [currentRank] at h
  · rfl
  · split at h <;> omega
  · split at h <;> omega
  · apply congrArg some
    apply Fin.ext
    split_ifs at h <;> omega

def insertedEquiv (hg : g ≤ m) (σ : TripleOrder) : InsertSites m ≃ Fin (m+2+1) :=
  Equiv.ofBijective (fun i => ⟨insertedRank g σ i,Nat.lt_succ_of_le (insertedRank_le hg σ i)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => insertedRank_injective g σ (congrArg Fin.val h),by
        simp only [InsertSites,Fintype.card_sum,Fintype.card_fin]
        omega⟩)

def currentEquiv (hg : g ≤ m) : Option (Fin m) ≃ Fin (m+1) :=
  Equiv.ofBijective (fun i => ⟨currentRank g i,Nat.lt_succ_of_le (currentRank_le hg i)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => currentRank_injective g (congrArg Fin.val h),by simp⟩)

def childEquiv (hg : g ≤ m) (σ : TripleOrder) (q : InsertSites m) :
    InsertSites m ≃ Option (Fin (m+2)) :=
  (insertedEquiv hg σ).trans (currentEquiv (insertedRank_le hg σ q)).symm

theorem childEquiv_rank (hg : g ≤ m) (σ : TripleOrder) (q i : InsertSites m) :
    currentRank (insertedRank g σ q) (childEquiv hg σ q i) = insertedRank g σ i :=
  congrArg Fin.val ((currentEquiv (insertedRank_le hg σ q)).apply_symm_apply
    (insertedEquiv hg σ i))

@[simp] theorem childEquiv_current (hg : g ≤ m) (σ : TripleOrder) (q : InsertSites m) :
    childEquiv hg σ q q = none :=
  currentRank_injective (insertedRank g σ q) (childEquiv_rank hg σ q q)

def Ranked {ι : Type} (r : ι → ℕ) (d : ℝ) (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ x, F x ≠ 0 → ∀ i j, r i < r j → x i + d ≤ x j

theorem Ranked.rename {ι κ : Type} {r : ι → ℕ} {t : κ → ℕ} {F : (ι → ℝ) → ℝ}
    (h : Ranked r d F) (e : ι ≃ κ) (he : ∀ i, t (e i) = r i) :
    Ranked t d (Cubic.rename e F) := by
  intro x hx i j hij
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [he,he] at hij
  exact h (x ∘ e) hx i j hij

theorem Ranked.separated {f : Profile m} (h : Ranked (currentRank g) d f) :
    Separated g d f := by
  intro x hx
  constructor
  · intro i j hij
    apply h x hx
    simp only [currentRank]
    split_ifs <;> omega
  · intro i
    split <;> apply h x hx <;> simp only [currentRank] <;> split <;> omega

theorem Ranked.child {σ : TripleOrder} {F : (InsertSites m → ℝ) → ℝ}
    (h : Ranked (insertedRank g σ) d F) (hg : g ≤ m) (q : InsertSites m) :
    Separated (insertedRank g σ q) d (Cubic.rename (childEquiv hg σ q) F) :=
  (h.rename (childEquiv hg σ q) (childEquiv_rank hg σ q)).separated

end Hubbard.Line.Cubic
