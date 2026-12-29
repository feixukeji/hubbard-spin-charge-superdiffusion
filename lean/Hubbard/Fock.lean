module

public import Hubbard.Shiba
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod

/-!
# A finite Fock representation

Occupation configurations are finite sets of modes. Each lower-numbered
occupied mode contributes a minus sign, as in `verification/hubbard.py`.
The ordering can be any injective numbering of the modes.
-/

@[expose] public section

noncomputable section

namespace Hubbard

instance : Fintype Spin := ⟨{Spin.up, Spin.down}, fun s => by cases s <;> simp⟩

namespace Fock
variable {M : Type*} [DecidableEq M] (r : M → ℕ)

abbrev Op (M : Type*) := Matrix (Finset M) (Finset M) ℂ

def sign (i k : M) : ℂ := if r k < r i then -1 else 1

/-- Sign of the fermionic matrix element on configuration `s`. -/
def phase (i : M) (s : Finset M) : ℂ := ∏ k ∈ s, sign r i k

omit [DecidableEq M] in
private lemma sign_sq (i k : M) : sign r i k * sign r i k = 1 := by
  unfold sign
  split <;> simp

omit [DecidableEq M] in
private lemma phase_sq (i : M) (s : Finset M) : phase r i s * phase r i s = 1 := by
  unfold phase
  rw [← Finset.prod_mul_distrib]
  simp [sign_sq]

omit [DecidableEq M] in
private lemma phase_star (i : M) (s : Finset M) : star (phase r i s) = phase r i s := by
  unfold phase
  rw [star_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold sign
  split <;> simp

private lemma phase_erase (i : M) {k : M} {s : Finset M} (hk : k ∈ s) :
    phase r i (s.erase k) = sign r i k * phase r i s := by
  have e : phase r i (s.erase k) * sign r i k = phase r i s :=
    Finset.prod_erase_mul _ _ hk
  rw [← e, mul_left_comm, sign_sq, mul_one]

private lemma phase_insert (i : M) {k : M} {s : Finset M} (hk : k ∉ s) :
    phase r i (insert k s) = sign r i k * phase r i s := Finset.prod_insert hk

/-- The annihilation operator, with input configuration indexing the column. -/
def lower (i : M) : Op M := Matrix.of fun s t =>
  if i ∈ t then (if s = t.erase i then phase r i t else 0) else 0

lemma lower_apply (i : M) (s t : Finset M) :
    lower r i s t = if i ∈ t then (if s = t.erase i then phase r i t else 0) else 0 := rfl

lemma raise_apply (i : M) (s t : Finset M) :
    star (lower r i) s t = if i ∈ t then 0 else (if s = insert i t then phase r i t else 0) := by
  rw [Matrix.star_apply, lower_apply]
  by_cases hs : i ∈ s
  · rw [ite_eq_left hs]
    by_cases ht : t = s.erase i
    · subst t
      simp [Finset.insert_erase hs, phase_erase r i hs, sign, phase_star]
    · have hne : s ≠ insert i t ∨ i ∈ t := by
        by_cases hi : i ∈ t
        · exact Or.inr hi
        · exact Or.inl fun h => ht (by rw [h, Finset.erase_insert hi])
      rcases hne with h | h <;> simp [ht, h]
  · have hn : s ≠ insert i t := fun he => hs (by rw [he]; simp)
    simp [hs, hn]

variable [Fintype M]

lemma mul_lower (X : Op M) (i : M) (s t : Finset M) :
    (X * lower r i) s t = if i ∈ t then X s (t.erase i) * phase r i t else 0 := by
  by_cases hi : i ∈ t <;> simp [Matrix.mul_apply, lower_apply, hi, mul_ite]

lemma mul_raise (X : Op M) (i : M) (s t : Finset M) :
    (X * star (lower r i)) s t = if i ∈ t then 0 else X s (insert i t) * phase r i t := by
  simp only [Matrix.mul_apply, raise_apply]
  by_cases hi : i ∈ t <;> simp [hi, mul_ite]

theorem diag (i : M) : anti (lower r i) (star (lower r i)) = 1 := by
  apply Matrix.ext
  intro s t
  rw [anti, Matrix.add_apply, mul_raise, mul_lower, lower_apply, raise_apply, Matrix.one_apply]
  by_cases hi : i ∈ t
  · simp [hi, phase_erase r i hi, sign, Finset.insert_erase hi, ite_mul, phase_sq]
  · simp [hi, phase_insert r i hi, sign, Finset.erase_insert hi, ite_mul, phase_sq]

omit [Fintype M] [DecidableEq M] in
private lemma cancel (hr : Function.Injective r) {i j : M} (hij : i ≠ j) (a b : ℂ) :
    sign r i j * a * b + sign r j i * b * a = 0 := by
  rcases lt_or_gt_of_ne (hr.ne hij) with h | h <;>
    simp [sign, h, not_lt.mpr h.le, mul_comm a b]

theorem aa (hr : Function.Injective r) (i j : M) :
    anti (lower r i) (lower r j) = 0 := by
  apply Matrix.ext
  intro s t
  rw [anti, Matrix.add_apply, mul_lower, mul_lower, lower_apply, lower_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst j
    simp
  by_cases hi : i ∈ t
  · by_cases hj : j ∈ t
    · rw [Finset.erase_right_comm (s := t) (a := j) (b := i)]
      simp only [hi, hj, Finset.mem_erase, ne_eq, hij, Ne.symm hij, not_false_eq_true, true_and,
        ite_true, phase_erase r i hj, phase_erase r j hi]
      split
      · exact cancel r hr hij _ _
      · simp
    · simp [hj]
  · simp [hi]

theorem off (hr : Function.Injective r) {i j : M} (hij : i ≠ j) :
    anti (lower r i) (star (lower r j)) = 0 := by
  apply Matrix.ext
  intro s t
  rw [anti, Matrix.add_apply, mul_raise, mul_lower, lower_apply, raise_apply, Matrix.zero_apply]
  by_cases hi : i ∈ t
  · by_cases hj : j ∈ t
    · simp [hi, hj, hij.symm]
    · rw [Finset.erase_insert_of_ne hij.symm]
      simp only [hi, hj, Finset.mem_insert, Finset.mem_erase, hij,
        false_or, and_false, ite_true, ite_false, phase_insert r i hj, phase_erase r j hi]
      split
      · exact cancel r hr hij _ _
      · simp
  · simp [hi, hij]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Site-major order, up then down, on an open chain of length L. -/
def siteOrder {L : ℕ} (m : Fin L × Spin) : ℕ :=
  2 * m.1.val + match m.2 with | .up => 0 | .down => 1

theorem siteOrder_injective {L : ℕ} : Function.Injective (siteOrder (L := L)) := by
  rintro ⟨i, s⟩ ⟨j, t⟩ he
  cases s <;> cases t <;> simp [siteOrder] at he ⊢ <;> omega

/-- The full CAR family on the finite Fock space, in any mode order. -/
theorem car {order : ι × Spin → ℕ} (hr : Function.Injective order) :
    CAR (fun x s => lower order (x, s)) := by
  refine ⟨fun x s y t => aa order hr (x,s) (y,t), fun x s => diag order (x,s), ?_⟩
  intro x s y t hne
  apply off order hr
  intro he
  cases he
  exact hne.elim (fun h => h rfl) (fun h => h rfl)

def annihilator {L : ℕ} (x : Fin L) (s : Spin) : Op (Fin L × Spin) :=
  lower siteOrder (x, s)

theorem car_chain (L : ℕ) : CAR (annihilator (L := L)) := car siteOrder_injective

end Fock
end Hubbard
