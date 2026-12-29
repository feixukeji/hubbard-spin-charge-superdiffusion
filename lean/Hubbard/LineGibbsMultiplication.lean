module

public import Hubbard.LineSandwichCore
public import Hubbard.FiniteOrbit
public import Hubbard.RealComparison

/-!
# Multiplication in a finite Hubbard Gibbs Hilbert space

Right multiplication costs the imaginary half-time conjugation. Its norm
on a single interaction is controlled uniformly in the box and in its position.
-/

@[expose] public section
noncomputable section

open NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace Hubbard.Line.GibbsLR
open Thermal Cut ExpLocality

variable (p : Model) {n : ℕ}

abbrev Full (n : ℕ) := Thermal.GibbsSpace _ p.β (H p n (box n)) (H_self p n (box n))

def encode (n : ℕ) : Mat n →L[ℂ] Full p n :=
  (((Real.sqrt ‖(W p n (box n)).trace‖)⁻¹ : ℝ) : ℂ) •
    (GibbsSpace.valEquiv p.β (H p n (box n)) (H_self p n (box n))).symm.toLinearMap.toContinuousLinearMap

def g (X : Mat n) : ℝ := gibbsNorm (W p n (box n)) X

theorem norm_encode (X : Mat n) : ‖encode p n X‖ = g p X := by
  let e := GibbsSpace.valEquiv p.β (H p n (box n)) (H_self p n (box n))
  have he : inner ℂ (e.symm X) (e.symm X) = (W p n (box n) * (star X * X)).trace := by
    let _ : SeminormedAddCommGroup (Mat n) :=
      Thermal.gibbsSeminormed p.β (H p n (box n)) (H_self p n (box n))
    let _ : InnerProductSpace ℂ (Mat n) :=
      Thermal.gibbsInnerSpace p.β (H p n (box n)) (H_self p n (box n))
    change inner ℂ (e (e.symm X)) (e (e.symm X)) = _
    rw [e.apply_symm_apply, ← thermalInnerC_eq_inner _ (H_self p n (box n))]
    rfl
  have hh := congrArg norm he
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)] at hh
  change ‖(((Real.sqrt ‖(W p n (box n)).trace‖)⁻¹ : ℝ) : ℂ) • e.symm X‖ = _
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), g, gibbsNorm_eq (W_pos ..), norm_div,
    Real.sqrt_div (norm_nonneg _), ← hh, Real.sqrt_sq (norm_nonneg _), div_eq_inv_mul]

theorem g_nonneg (X : Mat n) : 0 ≤ g p X := gibbsNorm_nonneg ..

theorem g_sub (X Y : Mat n) : g p (X-Y) ≤ g p X + g p Y := by
  rw [← norm_encode, ← norm_encode, ← norm_encode, map_sub]
  exact norm_sub_le _ _

theorem g_sub_rev (X Y : Mat n) : g p (X-Y) = g p (Y-X) := by
  rw [← norm_encode, ← norm_encode, map_sub, map_sub, norm_sub_rev]

theorem g_evolve (t : ℝ) (X : Mat n) :
    g p (evolve t (H p n (box n)) X) = g p X := by
  unfold g gibbsNorm W
  rw [← thermalInnerC, thermalInnerC_evolve _ _ _ (H_self p _ _)]
  rfl

theorem g_mul_left (B X : Mat n) : g p (B*X) ≤ ‖B‖ * g p X := by
  have he : star (B*X)*(B*X) ≤ ‖B‖ ^ 2 • (star X*X) := by
    have h := star_left_conjugate_le_conjugate (CStarAlgebra.star_mul_le_algebraMap_norm_sq B) X
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc] at h
    simpa only [star_mul, mul_assoc] using h
  have ht := trace_mul_nonneg_of_posSemidef (W_pos p n (box n)).posSemidef (Matrix.le_iff.mp he)
  rw [mul_sub, Matrix.trace_sub, mul_smul_comm, Matrix.trace_smul, sub_nonneg] at ht
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg ht
    (trace_mul_nonneg_of_posSemidef (W_pos p n (box n)).posSemidef
      (Matrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg (B*X))))
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hn
  rw [g, g, gibbsNorm_eq (W_pos ..), gibbsNorm_eq (W_pos ..), norm_div, norm_div,
    ← Real.sqrt_sq (norm_nonneg B), ← Real.sqrt_mul (sq_nonneg _), ← mul_div_assoc]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hn (norm_nonneg _))

theorem star_Q (n : ℕ) : star (Q p n) = Q p n := by
  simp [Q, star_exp, star_smul, H_self]

theorem g_modular (X : Mat n) : g p (Q p n * star X * P p n) = g p X := by
  have he : (W p n (box n) * (star (Q p n * star X * P p n) * (Q p n * star X * P p n))).trace =
      (W p n (box n) * (star X * X)).trace := by
    rw [star_mul, star_mul, star_Q, star_P, star_star, ← Q_mul_Q]
    simp only [mul_assoc]
    rw [← mul_assoc (Q p n) (P p n), Q_mul_P, one_mul, Matrix.trace_mul_cycle' (Q p n)]
    simp only [← mul_assoc]
    rw [Matrix.trace_mul_cycle]
    simp only [mul_assoc, P_mul_Q, mul_one]
    rw [Matrix.trace_mul_comm X]
    simp only [mul_assoc]
  unfold g gibbsNorm
  rw [he]

theorem g_mul_right (B X : Mat n) : g p (X*B) ≤ ‖P p n * B * Q p n‖ * g p X := by
  have h := g_mul_left p (star (P p n * B * Q p n)) (Q p n * star X * P p n)
  rw [norm_star, g_modular] at h
  rw [← g_modular]
  refine le_trans (le_of_eq ?_) h
  rw [star_mul, star_mul, star_Q, star_mul, star_P]
  simp only [mul_assoc]
  rw [← mul_assoc (P p n) (Q p n), P_mul_Q, one_mul]

def multiplier := (1 + cutBound p) * strength p.U p.μ p.h

theorem multiplier_nonneg : 0 ≤ multiplier p :=
  mul_nonneg (add_nonneg zero_le_one (zero_le_one.trans (one_le_cutBound p))) (strength_nonneg ..)

theorem norm_term_half (n : ℕ) (i : ℤ) :
    ‖P p n * term n p.U p.μ p.h i * Q p n‖ ≤ cutBound p * strength p.U p.μ p.h := by
  have hz : ‖(p.β : ℂ) / 2‖ ≤ |p.β| := by
    norm_num [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have h := ExpLocality.conjugate_le (c := i) (X := term n p.U p.μ p.h i) (box n)
    (thermalStrength_nonneg p) (scaled_le p n hz) (scaled_far p n _)
    (fun j hj => (term_far p n j i hj).smul_left _)
  rw [sum_scaled] at h
  exact h.trans (mul_le_mul_of_nonneg_left (norm_term ..) (zero_le_one.trans (one_le_cutBound p)))

theorem g_term_comm (i : ℤ) (X : Mat n) :
    g p (term n p.U p.μ p.h i * X - X * term n p.U p.μ p.h i) ≤ multiplier p * g p X := by
  let B := term n p.U p.μ p.h i
  refine (g_sub p _ _).trans ((add_le_add (g_mul_left p B X) (g_mul_right p B X)).trans ?_)
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (g_nonneg p _)
  rw [multiplier, add_mul, one_mul]
  exact add_le_add (norm_term ..) (norm_term_half p n i)

theorem W_le_erase (n : ℕ) (S : Finset ℤ) (i : ℤ) :
    W p n S ≤ cutBound p • W p n (S.erase i) := by
  apply Cut.le_smul_of_ratio (W_pos ..) (W_pos ..)
  have h := (weight_estimates p n S i 1).rev ∅ (Finset.empty_subset _) 0 zero_lt_one
  simpa only [Cut.ratio, cutSet_insert, cutSet_empty, Nat.cast_zero, add_zero] using h

def cut (i : ℤ) (t : ℝ) (X : Mat n) := evolve t (H p n ((box n).erase i)) X

theorem g_cut (i : ℤ) (t : ℝ) (X : Mat n) : g p (cut p i t X) ≤ cutBound p ^ 2 * g p X := by
  let S := (box n).erase i
  have ht : gibbsNorm (W p n S) (cut p i t X) = gibbsNorm (W p n S) X := by
    unfold gibbsNorm W cut
    rw [← thermalInnerC, thermalInnerC_evolve _ _ _ (H_self p _ _)]
    rfl
  have hC := zero_le_one.trans (one_le_cutBound p)
  have ha := W_erase_le p n (box n) i
  have hb := W_le_erase p n (box n) i
  refine (gibbsNorm_le_of_comparable (W_pos ..) (W_pos ..) hb ha hC (cut p i t X)).trans ?_
  rw [ht, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (gibbsNorm_le_of_comparable (W_pos ..) (W_pos ..) ha hb hC X) hC

end Hubbard.Line.GibbsLR
