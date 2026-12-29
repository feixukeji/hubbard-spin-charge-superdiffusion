module

public import Hubbard.Replica
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Matrix residuals tested against an arbitrary state

An arbitrary positive functional on a finite matrix algebra has a density
matrix. Testing the residual on two replicas in its tensor product with a
Gibbs state costs no factor depending on either matrix dimension.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Matrix Kronecker

namespace Hubbard.Cut
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Matrix of a linear functional with respect to the trace pairing. -/
def density (f : Matrix ι ι ℂ →ₗ[ℂ] ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => f (Matrix.single j i 1)

theorem trace_density_mul (f : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (X : Matrix ι ι ℂ) :
    (density f * X).trace = f X := by
  have he : (∑ i, ∑ j, X j i • Matrix.single j i (1:ℂ)) = X := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
  calc
    _ = f (∑ i, ∑ j, X j i • Matrix.single j i (1:ℂ)) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, density, Matrix.of_apply,
        map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = _ := by rw [he]

theorem density_pos (f : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (hf : ∀ X, X.PosSemidef → 0 ≤ f X) :
    (density f).PosSemidef := by
  let g : Matrix ι ι ℂ →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ f (fun X h => hf X (Matrix.nonneg_iff_posSemidef.mp h))
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j
    change star (g (Matrix.single i j 1)) = g (Matrix.single j i 1)
    rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
  · intro x
    have h := hf _ (Matrix.posSemidef_vecMulVec_self_star x)
    rw [← trace_density_mul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at h
    exact h

theorem trace_density (f : Matrix ι ι ℂ →ₗ[ℂ] ℂ) : (density f).trace = f 1 := by
  simpa only [mul_one] using trace_density_mul f 1

omit [DecidableEq ι] [Fintype ι] in
/-- Expansion of the recursively defined residual over all cut patterns. -/
theorem residual_powerset (δ : ℝ) (W : Finset ℕ → Matrix ι ι ℂ) (N : ℕ) (S : Finset ℕ) :
    residual δ W N S =
      ∑ D ∈ (Finset.range N).powerset, (-(δ : ℂ)) ^ D.card • W (D ∪ S) := by
  induction N generalizing S with
  | zero => simp [residual]
  | succ N ih =>
    rw [residual, ih, ih, Finset.range_add_one, Finset.sum_powerset_insert
      (Finset.notMem_range_self), sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro D hd
    have hn : N ∉ D := fun h => Finset.notMem_range_self (Finset.mem_powerset.mp hd h)
    rw [Finset.card_insert_of_notMem hn, pow_succ', ← neg_smul, smul_smul,
      Finset.union_insert, Finset.insert_union]

variable [Nonempty ι] {W : Finset ℕ → Matrix ι ι ℂ} {N : ℕ} {C : ℝ}

/-- Conjugating by an inverse square root of the uncut weight gives a
dimension-free operator norm bound. -/
theorem Estimates.norm_conjugated_residual (h : Estimates W N C) (hC : 1 ≤ C)
    (P : Matrix ι ι ℂ) (hs : star P = P) (hi : P * W ∅ * P = 1) :
    ‖P * residual (delta C) W N ∅ * P‖ ≤ rho C ^ N := by
  have hpos := star_left_conjugate_nonneg
    (h.residual_pos hC le_rfl (Finset.empty_subset _)).posSemidef.nonneg P
  have hle := star_left_conjugate_le_conjugate
    (h.residual_le hC le_rfl (Finset.empty_subset _)) P
  rw [hs] at hpos hle
  rw [mul_smul_comm, smul_mul_assoc, hi] at hle
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (pow_nonneg (rho_pos hC).le _) hpos).mpr
  rwa [Algebra.algebraMap_eq_smul_one]

/-- Pairing the full expansion against a normalized matrix functional
preserves the exponential bound, also for a singular density matrix. -/
theorem Estimates.weighted_sum_le (h : Estimates W N C) (hC : 1 ≤ C)
    (P : Matrix ι ι ℂ) (hs : star P = P) (hi : P * W ∅ * P = 1)
    {B : Matrix ι ι ℂ} (hb : B.PosSemidef) (A : Matrix ι ι ℂ) :
    ‖∑ D ∈ (Finset.range N).powerset, (-(delta C : ℂ)) ^ D.card *
      ((B * (A * (P * W D * P))).trace / B.trace)‖ ≤ rho C ^ N * ‖A‖ := by
  have hle (X : Matrix ι ι ℂ) : ‖(B * X).trace / B.trace‖ ≤ ‖X‖ := by
    by_cases hz : B.trace = 0
    · simp [hz]
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz), mul_comm]
    exact (norm_trace_mul_le_of_posSemidef hb X).trans
      (mul_le_mul_of_nonneg_right (Complex.re_le_norm _) (norm_nonneg _))
  have haux := (hle (A * (P * residual (delta C) W N ∅ * P))).trans <|
    (norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_left
      (h.norm_conjugated_residual hC P hs hi) (norm_nonneg A)
  rw [mul_comm ‖A‖] at haux
  simpa only [residual_powerset, Finset.union_empty, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    Finset.sum_div, mul_div_assoc] using haux

/-- A product test on two synchronized copies. The first is measured by
the given state, the second by the uncut Gibbs weight. -/
theorem Estimates.replica_state_le (h : Estimates W N C) (hC : 1 ≤ C)
    (P : Matrix ι ι ℂ) (hs : star P = P) (hi : P * W ∅ * P = 1)
    (f : Matrix ι ι ℂ →ₗ[ℂ] ℂ) (hf : ∀ X, X.PosSemidef → 0 ≤ f X) (h1 : f 1 = 1)
    (A : Matrix ι ι ℂ) :
    ‖∑ D ∈ (Finset.range N).powerset, (-(delta (2 * C ^ 2) : ℂ)) ^ D.card *
      (f (A * (P * W D * P)) * (W ∅ * (P * W D * P)).trace / (W ∅).trace -
       f (P * W D * P) * (W ∅ * (A * (P * W D * P))).trace / (W ∅).trace)‖ ≤
        rho (2 * C ^ 2) ^ N * (2 * ‖A‖) := by
  have hp : star (P ⊗ₖ P) = P ⊗ₖ P := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.star_eq_conjTranspose, hs]
  have hinv : (P ⊗ₖ P) * replicate W W ∅ * (P ⊗ₖ P) = 1 := by
    rw [replicate, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hi,
      Matrix.one_kronecker_one]
  have hb : (density f ⊗ₖ W ∅).PosSemidef :=
    (density_pos f hf).kronecker (h.pos ∅ (Finset.empty_subset _)).posSemidef
  have hle := (h.replicate_estimates h).weighted_sum_le (replica_constant hC) _ hp hinv hb
    (differenceTest A A)
  have hnorm : ‖differenceTest A A‖ ≤ 2 * ‖A‖ := by
    rw [two_mul]
    exact norm_differenceTest_le _ _
  have hr := rho_pos (replica_constant hC)
  refine le_trans (le_of_eq ?_) (hle.trans (mul_le_mul_of_nonneg_left hnorm (by positivity)))
  congr 1
  apply Finset.sum_congr rfl
  intro D _
  congr 1
  simp only [replicate, differenceTest, sub_mul, mul_sub, Matrix.trace_sub,
    ← Matrix.mul_kronecker_mul, one_mul, Matrix.trace_kronecker,
    trace_density_mul, trace_density, h1, sub_div]

end Hubbard.Cut

