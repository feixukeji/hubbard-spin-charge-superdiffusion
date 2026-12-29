module

public import Hubbard.LineSegment
public import Hubbard.RealComparison

/-!
# Finite-volume Lieb–Robinson estimates with velocity 8e

This argument only requires that the outer Hamiltonian generate the usual
Hubbard commutators on the specified interval. At each step, the exterior
commutator reduces to the two crossing bonds. They commute with the orbit
on the previous interval, yielding one further power of time.
-/

@[expose] public section
noncomputable section

open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Thermal
namespace LR

variable {n : ℕ} {a b : ℤ} {X K : Mat n} (p : Model)

/-- Equality of generators on a local algebra. -/
def Agrees (K : Mat n) (a b : ℤ) : Prop :=
  ∀ Y ∈ supp n (Set.Icc a b), Commute (K - H p n (box n)) Y

theorem agrees_full (n : ℕ) (a b : ℤ) : Agrees p (H p n (box n)) a b := by
  intro Y _
  rw [sub_self]
  exact Commute.zero_left _

theorem agrees_segment (hab : a ≤ b) :
    Agrees p (segment p n (a-1) (b+1)) a b := by
  intro Y hy
  exact segment_agrees p (by omega) (by simpa only [sub_add_cancel, add_sub_cancel_right] using hy)

/-- The difference commutator is bounded by the error of any observable
supported a single site further inside. -/
theorem commutator_le (hab : a ≤ b) (hag : Agrees p K a b)
    {Y Z : Mat n} (hy : Y ∈ supp n (Set.Icc a b))
    (hz : Z ∈ supp n (Set.Icc (a+1) (b-1))) :
    ‖(segment p n a b - K) * Y - Y * (segment p n a b - K)‖ ≤ 8 * ‖Y-Z‖ := by
  have he : Commute (segment p n a b - K - edge n a b) Y := by
    convert (exterior_comm p hab hy).sub_left (hag Y hy) using 1
    abel
  have hsub : (segment p n a b - K) * Y - Y * (segment p n a b - K) =
      edge n a b * (Y-Z) - (Y-Z) * edge n a b := by
    have h := he.eq
    rw [sub_mul, mul_sub] at h
    rw [mul_sub (edge n a b), sub_mul Y Z, (edge_comm hz).eq, sub_sub_sub_cancel_right]
    exact sub_eq_sub_iff_sub_eq_sub.mpr h
  rw [hsub]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  linarith [mul_le_mul_of_nonneg_right (norm_edge n a b) (norm_nonneg (Y-Z))]

theorem truncation (hab : a ≤ b) (hx : X ∈ supp n (Set.Icc a b)) (r : ℕ)
    (hK : star K = K) (hag : Agrees p K (a-r) (b+r)) (t : ℝ) :
    ‖evolve t K X - evolve t (segment p n (a-r) (b+r)) X‖ ≤
      ‖X‖ * ((8 * |t|) ^ (r+1) / (r+1).factorial) := by
  induction r generalizing K t with
  | zero =>
    simp only [Nat.cast_zero, add_zero, sub_zero] at hag ⊢
    refine evolve_sub_factorial_le _ _ _ hK 0 8 ?_ t
    intro u
    have h := commutator_le p hab hag (segment_evolve_mem p hx u) (zero_mem _)
    simpa only [sub_zero, norm_evolve_eq _ _ (segment_self p n a b), pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one] using h
  | succ r ih =>
    have h₁ : a - (↑(r+1) : ℤ) = a - r - 1 := by omega
    have h₂ : b + (↑(r+1) : ℤ) = b + r + 1 := by omega
    rw [h₁, h₂] at hag ⊢
    refine evolve_sub_factorial_le _ _ _ hK (r+1) 8 ?_ t
    intro u
    have hs : X ∈ supp n (Set.Icc (a-r-1) (b+r+1)) :=
      supp_mono (Set.Icc_subset_Icc (by omega) (by omega)) hx
    have hs' : X ∈ supp n (Set.Icc (a-r) (b+r)) :=
      supp_mono (Set.Icc_subset_Icc (by omega) (by omega)) hx
    have hm := segment_evolve_mem p hs' u
    have hm' : evolve u (segment p n (a-r) (b+r)) X ∈
        supp n (Set.Icc (a-r-1+1) (b+r+1-1)) := by
      simpa only [sub_add_cancel, add_sub_cancel_right] using hm
    exact (commutator_le p (by omega) hag (segment_evolve_mem p hs u) hm').trans
      (mul_le_mul_of_nonneg_left (ih (segment_self p n (a-r-1) (b+r+1))
        (agrees_segment p (by omega)) u) (by norm_num))

/-- Velocity is independent of the on-site couplings, temperature and interval size. -/
theorem truncation_exp (hab : a ≤ b) (hx : X ∈ supp n (Set.Icc a b)) (r : ℕ)
    (hK : star K = K) (hag : Agrees p K (a-r) (b+r)) (t : ℝ) :
    ‖evolve t K X - evolve t (segment p n (a-r) (b+r)) X‖ ≤
      ‖X‖ * Real.exp (8 * Real.exp 1 * |t| - (r+1 : ℝ)) := by
  refine (truncation p hab hx r hK hag t).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  simpa only [Nat.cast_succ] using factorial_bound_exp 8 (by norm_num) t (r+1)

/-- In particular, for every finite open box. -/
theorem box_truncation (hab : a ≤ b) (hx : X ∈ supp n (Set.Icc a b)) (r : ℕ) (t : ℝ) :
    ‖evolve t (H p n (box n)) X - evolve t (segment p n (a-r) (b+r)) X‖ ≤
      ‖X‖ * ((8 * |t|) ^ (r+1) / (r+1).factorial) :=
  truncation p hab hx r (H_self p _ _) (agrees_full p n _ _) t

end LR

end Hubbard.Line
