module

public import Hubbard.CARTrace
public import Mathlib.Data.Int.Interval

/-!
# Spectral projections for integer-valued observables on a finite chain

The interpolation formula is evaluated in any CAR representation. This
allows the same projections to be used in an isolated half-chain and
inside the physical ring.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Sector
open CARTrace

/-- All possible eigenvalues of twice a longitudinal total on n sites. -/
def levels (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) n

theorem levels_mem {n : ℕ} {v : ℤ} : v ∈ levels n ↔ |v| ≤ n := by
  rw [levels, Finset.mem_Icc, abs_le]

theorem levels_card (n : ℕ) : (levels n).card = 2*n + 1 := by
  rw [levels, Int.card_Icc]
  omega

theorem levels_neg {n : ℕ} {v : ℤ} (h : v ∈ levels n) : -v ∈ levels n := by
  rwa [levels_mem, abs_neg, ← levels_mem]

section
variable {A : Type*} [Ring A] [Algebra ℂ A]

def factors (z : ℤ) (X : A) : List ℤ → A
  | [] => 1
  | y :: v => (((z : ℂ) - y)⁻¹ • (X - (y : ℂ) • 1)) * factors z X v

def pick (n : ℕ) (z : ℤ) (X : A) : A := factors z X ((levels n).erase z).toList

theorem pick_comm (n : ℕ) (z : ℤ) {H X : A} (hc : Commute H X) :
    Commute H (pick n z X) := by
  unfold pick
  induction ((levels n).erase z).toList with
  | nil => exact Commute.one_right _
  | cons y v ih =>
    exact ((hc.sub_right ((Commute.one_right H).smul_right _)).smul_right _).mul_right ih

variable [StarRing A] [StarModule ℂ A]
  {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

theorem pick_mem (n : ℕ) (z : ℤ) {S : StarSubalgebra ℂ A} {X : A} (hx : X ∈ S) :
    pick n z X ∈ S := by
  unfold pick
  induction ((levels n).erase z).toList with
  | nil => exact one_mem S
  | cons y v ih =>
    exact mul_mem (S.smul_mem (sub_mem hx (S.smul_mem (one_mem _) _)) _) ih

omit [StarModule ℂ A] [StarModule ℂ B] in
theorem pick_map (n : ℕ) (z : ℤ) (Φ : A ≃⋆ₐ[ℂ] B) (X : A) :
    Φ (pick n z X) = pick n z (Φ X) := by
  unfold pick
  induction ((levels n).erase z).toList with
  | nil => exact map_one Φ
  | cons y v ih => rw [factors, map_mul, map_smul, map_sub, map_smul, map_one, ih, factors]

theorem pick_match (n : ℕ) (z : ℤ) {ι : Type*} {S : Set ι}
    {c : ι → Spin → A} {d : ι → Spin → B} {X : A} {Y : B} (h : Matches c d S X Y) :
    Matches c d S (pick n z X) (pick n z Y) := by
  unfold pick
  induction ((levels n).erase z).toList with
  | nil => exact Matches.one
  | cons y v ih => exact ((h.sub (Matches.one.smul _)).smul _).mul ih

end

private theorem factors_eq (z x : ℤ) (v : List ℤ) (hz : z ∉ v) (hx : x = z ∨ x ∈ v) :
    factors z (x : ℂ) v = if x = z then 1 else 0 := by
  induction v with
  | nil =>
    have h : x = z := by simpa using hx
    simp [factors, h]
  | cons y v ih =>
    rw [List.mem_cons, not_or] at hz
    rw [factors, smul_eq_mul, smul_eq_mul, mul_one]
    by_cases he : x = y
    · simp [he, Ne.symm hz.1]
    rw [List.mem_cons, or_iff_right he] at hx
    rw [ih hz.2 hx]
    by_cases hxz : x = z
    · have hn : (z : ℂ) - (y : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hz.1)
      simp [hxz, hn]
    · simp [hxz]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem factors_diag (z : ℤ) (v : List ℤ) (f : ι → ℂ) :
    factors z (Matrix.diagonal f) v = Matrix.diagonal (fun i => factors z (f i) v) := by
  induction v with
  | nil => simp only [factors, Matrix.diagonal_one]
  | cons y v ih =>
    rw [factors, ih, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub,
      ← Matrix.diagonal_smul, Matrix.diagonal_mul_diagonal]
    rfl

theorem pick_diag (n : ℕ) (z : ℤ) (f : ι → ℤ) (hf : ∀ i, f i ∈ levels n) :
    pick n z (Matrix.diagonal (fun i => (f i : ℂ))) =
      Matrix.diagonal (fun i => if f i = z then (1 : ℂ) else 0) := by
  rw [pick, factors_diag]
  congr 1
  funext i
  apply factors_eq
  · simp
  · by_cases h : f i = z
    · exact Or.inl h
    · exact Or.inr (by simp [h, hf])

end Hubbard.Sector
