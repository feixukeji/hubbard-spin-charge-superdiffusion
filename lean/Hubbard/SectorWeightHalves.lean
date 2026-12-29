module

public import Hubbard.SectorWeightProduct
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Matching opposite longitudinal totals in the two halves of a ring
-/

@[expose] public section
noncomputable section

namespace Hubbard.Sector
open Fock Line Thermal

variable {n : ℕ} (s q : Bool) (p : Model)

def first (n : ℕ) : Fin n ↪ Fin (n+n) where
  toFun := Fin.castAdd n
  inj' := fun _ _ h => Fin.ext (congrArg (fun i : Fin (n+n) => i.val) h)

def second (n : ℕ) : Fin n ↪ Fin (n+n) where
  toFun := Fin.natAdd n
  inj' := by
    intro i j h
    have h' : n + i.val = n + j.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel h')

theorem halves_disjoint (n : ℕ) :
    Disjoint (Set.range (first n)) (Set.range (second n)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
  have he : n + j.val = i.val := congrArg Fin.val hj
  omega

theorem value_halves (b : Bool) (j : Channel) (t : Edge.Conf (n+n)) :
    value b j id t = value b j (first n) t + value b j (second n) t := by
  cases b
  · simp [value]
  · simp only [value, ite_true, id]
    exact Fin.sum_univ_add (siteValue j t)

theorem label_halves (t : Edge.Conf (n+n)) :
    label s q id t = label s q (first n) t + label s q (second n) t :=
  Prod.ext (value_halves _ _ _) (value_halves _ _ _)

private theorem sum_match (x y : ℤ × ℤ) (hx : x ∈ labels n) :
    (∑ z ∈ labels n, (if x = z then (1 : ℂ) else 0) *
      (if y = -z then 1 else 0)) = if x + y = 0 then 1 else 0 := by
  rw [Finset.sum_eq_single_of_mem x hx (fun z _ h => by simp [Ne.symm h]),
    ite_eq_left (rfl : x = x), one_mul, add_comm x y]
  simp only [eq_neg_iff_add_eq_zero]

theorem zeroProjection_halves (n : ℕ) :
    zeroProjection s q (n+n) =
      ∑ z ∈ labels n, halfP s q (first n) z * halfP s q (second n) (-z) := by
  simp only [zeroProjection, projection_physical, halfP, projection_diag,
    Matrix.diagonal_mul_diagonal, sum_diag]
  congr 1
  funext t
  rw [label_halves]
  exact (sum_match _ _ (label_mem s q (first n) t)).symm

def splitH (n : ℕ) := halfH p (first n) + halfH p (second n)

theorem split_probability (n : ℕ) :
    gibbs p.β (splitH p n) (zeroProjection s q (n+n)) =
      ∑ z ∈ labels n, weight s q n p.β p.U p.μ p.h z *
        weight s q n p.β p.U p.μ p.h (-z) := by
  rw [zeroProjection_halves, gibbs, Finset.mul_sum, Matrix.trace_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun z _ =>
    half_product p s q _ _ (halves_disjoint n) z (-z)

theorem split_lower (hh : s = true → p.h = 0) (hμ : q = true → p.μ = 0) (n : ℕ) :
    1 / (2*(n : ℝ) + 1)^2 ≤ (gibbs p.β (splitH p n) (zeroProjection s q (n+n))).re := by
  rw [split_probability]
  exact collision_lower s q n p.β p.U p.μ p.h hh hμ

end Hubbard.Sector
