module

public import Hubbard.EdgeJump

/-!
# Positive hopping matrix elements with species-major Fock order
-/

@[expose] public section
noncomputable section

namespace Hubbard.Edge
open Fock
open Classical

variable {L : ℕ}

def rank (m : Fin L × Spin) : ℕ :=
  m.1.val + if m.2 = .up then 0 else L

theorem rank_injective (L : ℕ) : Function.Injective (rank (L := L)) := by
  rintro ⟨i,σ⟩ ⟨j,τ⟩ he
  cases σ <;> cases τ <;> simp [rank] at he ⊢ <;> omega

def c (i : Fin L) (σ : Spin) : Chain.Space L := lower rank (i,σ)

theorem car (L : ℕ) : CAR (c (L := L)) := Fock.car (rank_injective L)

theorem move_iff_erase {x y : Fin L} (hne : x ≠ y) (s r : Conf L) (σ : Spin) :
    Move x y s r σ ↔
      (y,σ) ∈ r ∧ (x,σ) ∉ r ∧ s = insert (x,σ) (r.erase (y,σ)) := by
  constructor
  · intro h
    have hy := h y σ
    have hx := h x σ
    simp [occ, delta, hne, hne.symm] at hx hy
    have hx' : (x,σ) ∈ s ∧ (x,σ) ∉ r := by split_ifs at hx <;> first | omega | simp_all
    have hy' : (y,σ) ∉ s ∧ (y,σ) ∈ r := by split_ifs at hy <;> first | omega | simp_all
    refine ⟨hy'.2, hx'.2, ?_⟩
    ext m
    by_cases h1 : m = (x,σ)
    · simp [h1,hx'.1]
    by_cases h2 : m = (y,σ)
    · simp [h2,hy'.1,hne.symm]
    obtain ⟨i,τ⟩ := m
    have hh := h i τ
    have hz : (if τ = σ then delta x y i else 0) = 0 := by
      by_cases ht : τ = σ
      · subst τ; simp at h1 h2; simp [delta,h1,h2]
      · simp [ht]
    rw [hz, sub_eq_zero] at hh
    rw [Finset.mem_insert, Finset.mem_erase, or_iff_right h1, and_iff_right h2]
    unfold occ at hh
    split_ifs at hh <;> first | omega | simp_all
  · rintro ⟨hy,hx,rfl⟩ i τ
    by_cases ht : τ = σ
    · subst τ
      by_cases hi : i = x
      · simp [occ, delta, hi, hne, hx]
      by_cases hj : i = y
      · simp [occ, delta, hj, hne.symm, hy]
      simp [occ, delta, hi, hj]
    · simp [occ, ht]

theorem adjacent_phase {x y : Fin L} (h : Neighbours x y) (σ : Spin) (r : Conf L)
    (hy : (y,σ) ∈ r) (hx : (x,σ) ∉ r) :
    phase rank (x,σ) (r.erase (y,σ)) * phase rank (y,σ) r = 1 := by
  have he : phase rank (y,σ) (r.erase (y,σ)) = phase rank (y,σ) r := by
    simpa only [phase, sign, lt_self_iff_false, ite_false, mul_one] using
      (Finset.prod_erase_mul (s := r) (fun z => sign rank (y,σ) z) hy)
  rw [← he, phase, phase, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun z hz => ?_
  obtain ⟨hy',hr⟩ := Finset.mem_erase.mp hz
  have hx' : z ≠ (x,σ) := fun he => hx (he ▸ hr)
  have hi := (rank_injective L).ne hx'
  have hj := (rank_injective L).ne hy'
  have hn : rank (x,σ) + 1 = rank (y,σ) ∨ rank (y,σ) + 1 = rank (x,σ) := by
    unfold Neighbours at h; unfold rank; dsimp; omega
  unfold sign
  split_ifs <;> first | omega | simp

theorem hop_entry {x y : Fin L} (h : Neighbours x y) (σ : Spin) (s r : Conf L) :
    hop c x y σ s r = if Move x y s r σ then 1 else 0 := by
  have hn : x ≠ y := fun he => by subst y; unfold Neighbours at h; omega
  simp only [hop, c, mul_lower, raise_apply, move_iff_erase hn, Finset.mem_erase,
    Prod.mk.injEq, and_true, hn, ne_eq, not_false_eq_true, true_and]
  by_cases hy : (y,σ) ∈ r
  · by_cases hx : (x,σ) ∈ r
    · simp [hy,hx]
    · by_cases hs : s = insert (x,σ) (r.erase (y,σ))
      · simp [hy, hx, hs, adjacent_phase h σ r hy hx]
      · simp [hy, hx, hs]
  · simp [hy]

theorem directed_entry {x y : Fin L} (h : Neighbours x y) (s r : Conf L) :
    (hop c x y .up + hop c x y .down) s r = if Jump x y s r then 1 else 0 := by
  have hn : x ≠ y := fun he => by subst y; unfold Neighbours at h; omega
  rw [Matrix.add_apply, hop_entry h, hop_entry h]
  by_cases h' : Jump x y s r
  · rcases h'.move h with hu | hd
    · simp [h', hu, show ¬ Move x y s r .down from move_exclusive hn hu]
    · simp [h', hd, show ¬ Move x y s r .up from fun hu => move_exclusive hn hu hd]
  · simp [h', show ¬ Move x y s r .up from mt Move.jump h',
      show ¬ Move x y s r .down from mt Move.jump h']

theorem bond_entry {x y : Fin L} (h : Neighbours x y) (s r : Conf L) :
    bond c x y s r = (if Jump x y s r then 1 else 0) + (if Jump y x s r then 1 else 0) := by
  rw [bond, Matrix.add_apply, directed_entry h, directed_entry (x := y) (y := x) (Or.symm h)]

end Hubbard.Edge

