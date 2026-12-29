module

public import Hubbard.LineDynamics
public import Hubbard.ChainEmbedding
public import Hubbard.LineMixing
public import Hubbard.CutPositivity
import Mathlib.Tactic.Module

/-!
# Comparing cut thermal weights inside a finite box

Deleting a finite set of interactions increases the weight by at most
a fixed factor per deletion in the positive matrix order. Conjugation
by the inverse square root of the full weight turns this into a norm
bound. The extra observable in the sandwich costs only its half-time
evolution, uniformly in the box for a local family.
-/

@[expose] public section
noncomputable section

open Filter Topology NormedSpace
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Hubbard.Line

open ExpLocality

variable (p : Model)

/-- The inverse square root of the uncut Gibbs matrix. -/
def P (n : ℕ) : Mat n := exp (((p.β : ℂ)/2) • H p n (box n))

/-- The positive square root of the uncut Gibbs matrix. -/
def Q (n : ℕ) : Mat n := exp (-(((p.β : ℂ)/2) • H p n (box n)))

def sandwich (n : ℕ) (S : Finset ℤ) (A : Mat n) : Mat n :=
  P p n * A * W p n S * P p n

/-- The cut functional in the finite matrix algebra. -/
def psi (φ : ChainAlg →L[ℂ] ℂ) (D : Finset ℤ) (n : ℕ) (A : Mat n) : ℂ :=
  φ (boxEmbed n (sandwich p n (box n \ D) A))

variable (n : ℕ) (S D : Finset ℤ)

theorem star_P : star (P p n) = P p n := by simp [P, star_exp, star_smul, H_self]

@[simp] theorem P_mul_Q : P p n * Q p n = 1 := by
  rw [P, Q, ← Matrix.exp_add_of_commute _ _
    (Commute.refl (((p.β : ℂ)/2) • H p n (box n))).neg_right,
    add_neg_cancel, exp_zero]

@[simp] theorem Q_mul_P : Q p n * P p n = 1 := by
  rw [P, Q, ← Matrix.exp_add_of_commute _ _
    (Commute.refl (((p.β : ℂ)/2) • H p n (box n))).neg_left,
    neg_add_cancel, exp_zero]

theorem Q_mul_Q : Q p n * Q p n = W p n (box n) := by
  rw [Q, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), W, Thermal.boltzmann]
  congr 1
  module

@[simp] theorem P_mul_W_mul_P : P p n * W p n (box n) * P p n = 1 := by
  rw [← Q_mul_Q, ← mul_assoc, P_mul_Q, one_mul, Q_mul_P]

theorem sandwich_full (X : Family) :
    sandwich p n (box n) (X n) = act p ((p.β : ℂ)/2) X n := by
  rw [sandwich, ← Q_mul_Q, mul_assoc (P p n * X n), mul_assoc (Q p n), Q_mul_P, mul_one]
  rfl

theorem sandwich_factor (S : Finset ℤ) (X : Family) :
    sandwich p n S (X n) = act p ((p.β : ℂ)/2) X n * sandwich p n S 1 := by
  change _ = P p n * X n * Q p n * _
  rw [sandwich, sandwich, mul_one, ← mul_assoc, ← mul_assoc, mul_assoc _ (Q p n),
    Q_mul_P, mul_one]

theorem sandwich_left (B : Family) (Z : Mat n) :
    sandwich p n S (B n * Z) = act p ((p.β : ℂ)/2) B n * sandwich p n S Z := by
  change _ = P p n * B n * Q p n * _
  rw [sandwich, sandwich, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (Q p n),
    ← mul_assoc (Q p n), Q_mul_P, one_mul]

theorem conj_thermal_mul (A : Mat n) :
    conj p (-(p.β : ℂ)) n S A * W p n S = W p n S * A := by
  rw [conj, W, Thermal.boltzmann, mul_assoc,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl ((-(p.β : ℂ)) • H p n S)).neg_left,
    neg_add_cancel, exp_zero, mul_one]

theorem sandwich_right (B : Family) (Z : Mat n) :
    sandwich p n S (Z * conj p (-(p.β : ℂ)) n S (B n)) =
      sandwich p n S Z * act p (-((p.β : ℂ)/2)) B n := by
  have he : act p (-((p.β : ℂ)/2)) B n = Q p n * B n * P p n := by
    rw [act, conj, neg_smul, neg_neg]
    rfl
  rw [he, sandwich, sandwich, ← mul_assoc, mul_assoc _ (conj p _ _ _ _), conj_thermal_mul,
    ← mul_assoc _ (Q p n * B n), ← mul_assoc _ (Q p n), mul_assoc _ (P p n) (Q p n),
    P_mul_Q, mul_one]
  simp only [mul_assoc]

theorem W_erase_le (i : ℤ) : W p n (S.erase i) ≤ cutBound p • W p n S := by
  apply Cut.le_smul_of_ratio (W_pos ..) (W_pos ..)
  have h := (weight_estimates p n S i 1).bound ∅ (Finset.empty_subset _) 0 zero_lt_one
  simpa only [Cut.ratio, cutSet_insert, cutSet_empty, Nat.cast_zero, add_zero] using h

/-- Multiplicative Loewner bound for any finite pattern of deleted terms. -/
theorem W_sdiff_le : W p n (S \ D) ≤ (cutBound p)^D.card • W p n S := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert i D hi ih =>
    have he : S \ insert i D = (S \ D).erase i := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or, Finset.mem_erase]
      tauto
    rw [he, Finset.card_insert_of_notMem hi, pow_succ', mul_smul]
    apply (W_erase_le p n _ _).trans
    apply Matrix.le_iff.mpr
    rw [← smul_sub]
    exact (Matrix.le_iff.mp ih).smul (zero_le_one.trans (one_le_cutBound p))

theorem sandwich_one_nonneg : 0 ≤ sandwich p n S 1 := by
  have h := star_left_conjugate_nonneg (W_pos p n S).posSemidef.nonneg (P p n)
  rw [sandwich, mul_one]
  rwa [star_P] at h

theorem norm_sandwich_one_le :
    ‖sandwich p n (box n \ D) 1‖ ≤ cutBound p ^ D.card := by
  have h := star_left_conjugate_le_conjugate (W_sdiff_le p n (box n) D) (P p n)
  rw [star_P, mul_smul_comm, smul_mul_assoc, P_mul_W_mul_P] at h
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (pow_nonneg
    (zero_le_one.trans (one_le_cutBound p)) _) (sandwich_one_nonneg ..)).mpr
  rw [sandwich, mul_one, Algebra.algebraMap_eq_smul_one]
  exact h

variable {X : Family}

theorem Local.sandwich_bounded (hx : Local X) (D : Finset ℤ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ‖sandwich p n (box n \ D) (X n)‖ ≤ M := by
  obtain ⟨M, hM, hm⟩ := (hx.act_quasi p ((p.β : ℂ)/2)).bounded
  refine ⟨M * cutBound p ^ D.card, mul_pos hM (pow_pos (zero_lt_one.trans_le
    (one_le_cutBound p)) _), ?_⟩
  filter_upwards [hm] with n hn
  rw [sandwich_factor]
  exact norm_mul_le_of_le hn (norm_sandwich_one_le p n D)

theorem Local.psi_bounded (φ : ChainAlg →L[ℂ] ℂ) (hx : Local X) (D : Finset ℤ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ‖psi p φ D n (X n)‖ ≤ M := by
  obtain ⟨M, hM, hm⟩ := hx.sandwich_bounded p D
  refine ⟨(‖φ‖+1)*M, by positivity, ?_⟩
  filter_upwards [hm] with n hn
  apply (φ.le_opNorm _).trans
  rw [norm_boxEmbed]
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one) hn (norm_nonneg _) (by positivity)

end Hubbard.Line
