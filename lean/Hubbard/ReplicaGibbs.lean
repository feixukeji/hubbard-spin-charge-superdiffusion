module

public import Hubbard.Replica
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-!
# Weighted trace estimates in the state norm

The two copies may have different sizes. Matrix comparisons use Loewner
order. In particular no commutation between weights and observables enters
the estimates.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder MatrixOrder Matrix Kronecker Matrix.Norms.L2Operator
namespace Hubbard.Cut

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B R : Matrix ι ι ℂ} {r C : ℝ}

/-- The norm of X in the state associated to a positive weight A. -/
def gibbsNorm (A X : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (((A * (star X * X)).trace / A.trace).re)

omit [DecidableEq ι] in
lemma gibbsNorm_nonneg (A X : Matrix ι ι ℂ) : 0 ≤ gibbsNorm A X := Real.sqrt_nonneg _

lemma gibbsNorm_eq (hA : A.PosDef) (X : Matrix ι ι ℂ) :
    gibbsNorm A X = Real.sqrt ‖(A * (star X * X)).trace / A.trace‖ := by
  have hp : 0 ≤ (A * (star X * X)).trace := trace_mul_nonneg_of_posSemidef hA.posSemidef
    (Matrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg X))
  have ht : 0 ≤ (A * (star X * X)).trace / A.trace := by
    rw [Complex.eq_coe_norm_of_nonneg hp, Complex.eq_coe_norm_of_nonneg hA.posSemidef.trace_nonneg,
      ← Complex.ofReal_div]
    rw [Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by positivity, rfl⟩
  rw [gibbsNorm, ← Complex.ofReal_re ‖(A * (star X * X)).trace / A.trace‖,
    Complex.norm_of_nonneg' ht]

lemma gibbsNorm_one [Nonempty ι] (hA : A.PosDef) : gibbsNorm A 1 = 1 := by
  rw [gibbsNorm_eq hA, star_one, one_mul, mul_one, div_self hA.trace_pos.ne', norm_one, Real.sqrt_one]

lemma gibbsNorm_kronecker {D : Matrix κ κ ℂ} (hA : A.PosDef) (hD : D.PosDef)
    (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    gibbsNorm (A ⊗ₖ D) (X ⊗ₖ Y) = gibbsNorm A X * gibbsNorm D Y := by
  rw [gibbsNorm_eq (hA.kronecker hD), gibbsNorm_eq hA, gibbsNorm_eq hD]
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  rw [← div_mul_div_comm, norm_mul, Real.sqrt_mul (norm_nonneg _)]

lemma trace_pos_le_smul {T : Matrix ι ι ℂ} (hR : R.PosDef) (h : R ≤ r • A)
    (hT : T.PosSemidef) (hr : 0 ≤ r) : ‖(R * T).trace‖ ≤ r * ‖(A * T).trace‖ := by
  have he := trace_mul_nonneg_of_posSemidef (Matrix.le_iff.mp h) hT
  rw [sub_mul, Matrix.trace_sub, smul_mul_assoc, Matrix.trace_smul, sub_nonneg] at he
  have hs := CStarAlgebra.norm_le_norm_of_le_of_nonneg he
    (trace_mul_nonneg_of_posSemidef hR.posSemidef hT)
  rwa [norm_smul, Real.norm_of_nonneg hr] at hs

lemma trace_norm_le_smul (hR : R.PosDef) (h : R ≤ r • A) (hr : 0 ≤ r) :
    ‖R.trace‖ ≤ r * ‖A.trace‖ := by
  simpa only [mul_one] using trace_pos_le_smul hR h Matrix.PosSemidef.one hr

/-- Normalised state norms are comparable if the unnormalised weights are. -/
lemma gibbsNorm_le_of_comparable [Nonempty ι] (hA : A.PosDef) (hB : B.PosDef)
    (hAB : A ≤ C • B) (hBA : B ≤ C • A) (hC : 0 ≤ C) (X : Matrix ι ι ℂ) :
    gibbsNorm A X ≤ C * gibbsNorm B X := by
  have hX := Matrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg X)
  have hp := trace_pos_le_smul hA hAB hX hC
  have ht := trace_norm_le_smul hB hBA hC
  rw [gibbsNorm_eq hA, gibbsNorm_eq hB, norm_div, norm_div,
    ← Real.sqrt_sq hC, ← Real.sqrt_mul (sq_nonneg C)]
  refine Real.sqrt_le_sqrt ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (norm_pos_iff.mpr hA.trace_pos.ne')
    (norm_pos_iff.mpr hB.trace_pos.ne')]
  refine (mul_le_mul hp ht (norm_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- A Cauchy-Schwarz inequality with the measure on the left possibly smaller
than the reference measure on the right. -/
lemma state_cs (hA : A.PosDef) (hR : R.PosDef) (h : R ≤ r • A) (hr : 0 ≤ r)
    (X Y : Matrix ι ι ℂ) :
    ‖(R * (star X * Y)).trace / A.trace‖ ≤ r * (gibbsNorm A X * gibbsNorm A Y) := by
  let f : Matrix ι ι ℂ →ₚ[ℂ] ℂ := .mk₀
    ((Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mul ℂ _ R)) (fun _ hT =>
      trace_mul_nonneg_of_posSemidef hR.posSemidef (Matrix.nonneg_iff_posSemidef.mp hT))
  have hcs : ‖(R * (star X * Y)).trace‖ ≤
      Real.sqrt ‖(R * (star X * X)).trace‖ * Real.sqrt ‖(R * (star Y * Y)).trace‖ :=
    PositiveLinearMap.norm_map_star_mul_le f X Y
  have hs (T : Matrix ι ι ℂ) : Real.sqrt ‖(R * (star T * T)).trace‖ ≤
      Real.sqrt r * Real.sqrt ‖(A * (star T * T)).trace‖ := by
    rw [← Real.sqrt_mul hr]
    exact Real.sqrt_le_sqrt (trace_pos_le_smul hR h
      (Matrix.nonneg_iff_posSemidef.mp (star_mul_self_nonneg T)) hr)
  rw [norm_div, gibbsNorm_eq hA, gibbsNorm_eq hA, norm_div, norm_div,
    Real.sqrt_div (norm_nonneg _), Real.sqrt_div (norm_nonneg _), div_mul_div_comm,
    Real.mul_self_sqrt (norm_nonneg _), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right (hcs.trans ?_) (norm_nonneg _)
  refine (mul_le_mul (hs X) (hs Y) (by positivity) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, Real.mul_self_sqrt hr]

/-- At a cut, factorisation of the two square observables gives an exact
product of norms. Only X†X, not X, needs to commute with Y. -/
lemma gibbsNorm_mul_eq [Nonempty ι] (hA : A.PosDef) (X Y : Matrix ι ι ℂ)
    (hc : Commute (star X * X) Y)
    (hf : (A * ((star X * X) * (star Y * Y))).trace * A.trace =
      (A * (star X * X)).trace * (A * (star Y * Y)).trace) :
    gibbsNorm A (X * Y) = gibbsNorm A X * gibbsNorm A Y := by
  have he : star Y * (star X * X) = (star X * X) * star Y := by
    simpa only [star_mul, star_star] using congrArg star hc.eq
  have hk : star (X * Y) * (X * Y) = (star X * X) * (star Y * Y) := by
    rw [star_mul, ← mul_assoc, mul_assoc (star Y), he, mul_assoc]
  rw [gibbsNorm_eq hA, gibbsNorm_eq hA, gibbsNorm_eq hA, hk,
    ← Real.sqrt_mul (norm_nonneg _), ← norm_mul, div_mul_div_comm, ← hf,
    mul_div_mul_right _ _ hA.trace_pos.ne']

variable [Nonempty ι] {W : Finset ℕ → Matrix ι ι ℂ} {N : ℕ}

/-- One cut suffices to compare a second moment of a product to the individual
second moments. This is the only estimate here that requires a separating cut. -/
lemma Estimates.gibbsNorm_mul_le (h : Estimates W N C) (hC : 1 ≤ C) (hN : 0 < N)
    (X Y : Matrix ι ι ℂ) (hc : Commute (star X * X) Y)
    (hf : (W {0} * ((star X * X) * (star Y * Y))).trace * (W {0}).trace =
      (W {0} * (star X * X)).trace * (W {0} * (star Y * Y)).trace) :
    gibbsNorm (W ∅) (X * Y) ≤ C ^ 3 * (gibbsNorm (W ∅) X * gibbsNorm (W ∅) Y) := by
  have hA := h.pos ∅ (Finset.empty_subset _)
  have hB := h.pos {0} (Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hN))
  have hAB := le_smul_of_ratio hB hA (h.rev ∅ (Finset.empty_subset _) 0 hN)
  have hBA := le_smul_of_ratio hA hB (h.bound ∅ (Finset.empty_subset _) 0 hN)
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have h' := gibbsNorm_le_of_comparable hB hA hBA hAB hC0
  refine (gibbsNorm_le_of_comparable hA hB hAB hBA hC0 (X * Y)).trans ?_
  rw [gibbsNorm_mul_eq hB X Y hc hf]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (h' X) (h' Y)
    (gibbsNorm_nonneg _ _) (mul_nonneg hC0 (gibbsNorm_nonneg _ _))) hC0).trans ?_
  exact le_of_eq (by ring)

/-- The residual's order bound controls a difference of pairings using the
state norm on each of the four factors. -/
theorem Estimates.pairing_difference (h : Estimates W N C) (hC : 1 ≤ C)
    (X Y X' Y' : Matrix ι ι ℂ)
    (hf : ∀ S, S ⊆ Finset.range N → S.Nonempty →
      (W S * (star X * Y - star X' * Y')).trace = 0) :
    ‖(W ∅ * (star X * Y - star X' * Y')).trace / (W ∅).trace‖ ≤
      rho C ^ N * (gibbsNorm (W ∅) X * gibbsNorm (W ∅) Y +
        gibbsNorm (W ∅) X' * gibbsNorm (W ∅) Y') := by
  have hp := h.pos ∅ (Finset.empty_subset _)
  have hR := h.residual_pos hC le_rfl (Finset.empty_subset _)
  have hle := h.residual_le hC le_rfl (Finset.empty_subset _)
  have hcs := state_cs hp hR hle (pow_nonneg (rho_pos hC).le _)
  rw [← trace_residual_eq (delta C) _ hf N le_rfl ∅ (Finset.empty_subset _),
    mul_sub, Matrix.trace_sub, sub_div, mul_add]
  exact (norm_sub_le _ _).trans (add_le_add (hcs X Y) (hcs X' Y'))

omit [Nonempty ι] in
private lemma left_pairing (X Y : Matrix ι ι ℂ) :
    star (X ⊗ₖ (1 : Matrix ι ι ℂ)) * (Y ⊗ₖ (1 : Matrix ι ι ℂ)) =
      (star X * Y) ⊗ₖ (1 : Matrix ι ι ℂ) := by
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, one_mul]

omit [Nonempty ι] in
private lemma crossed_pairing (X Y : Matrix ι ι ℂ) :
    star (X ⊗ₖ (1 : Matrix ι ι ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ Y) =
      (star X) ⊗ₖ Y := by
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

/-- Exponential clustering of inner products, valid for arbitrary parities.
In particular X and Y need not commute. -/
theorem Estimates.cluster_inner (h : Estimates W N C) (hC : 1 ≤ C) (X Y : Matrix ι ι ℂ)
    (hf : ∀ S, S ⊆ Finset.range N → S.Nonempty →
      (W S * (star X * Y)).trace * (W S).trace =
      (W S * star X).trace * (W S * Y).trace) :
    ‖(W ∅ * (star X * Y)).trace / (W ∅).trace -
      ((W ∅ * star X).trace / (W ∅).trace) * ((W ∅ * Y).trace / (W ∅).trace)‖ ≤
      rho (2 * C ^ 2) ^ N * (2 * gibbsNorm (W ∅) X * gibbsNorm (W ∅) Y) := by
  have he : star (X ⊗ₖ (1 : Matrix ι ι ℂ)) * (Y ⊗ₖ (1 : Matrix ι ι ℂ)) -
      star (X ⊗ₖ (1 : Matrix ι ι ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ Y) = covarianceTest (star X) Y := by
    rw [left_pairing, crossed_pairing, covarianceTest]
  have hp := h.pos ∅ (Finset.empty_subset _)
  have hs := (h.replicate_estimates h).pairing_difference (replica_constant hC)
    (X ⊗ₖ (1 : Matrix ι ι ℂ)) (Y ⊗ₖ (1 : Matrix ι ι ℂ))
    (X ⊗ₖ (1 : Matrix ι ι ℂ)) ((1 : Matrix ι ι ℂ) ⊗ₖ Y) (by
      intro S hS hn
      rw [he, replicate, trace_test, sub_eq_zero]
      exact hf S hS hn)
  simp only [he, replicate, trace_test_div, gibbsNorm_kronecker hp hp, gibbsNorm_one hp,
    mul_one, one_mul] at hs
  rwa [mul_assoc 2 (gibbsNorm _ _), two_mul (gibbsNorm _ _ * _)]

/-- Difference of arbitrary observables in a state, with an exact coincidence
of their unnormalised traces after every nonempty cut. -/
theorem Estimates.test_difference (h : Estimates W N C) (hC : 1 ≤ C)
    (X Y : Matrix ι ι ℂ)
    (hf : ∀ S, S ⊆ Finset.range N → S.Nonempty → (W S * (X - Y)).trace = 0) :
    ‖(W ∅ * (X - Y)).trace / (W ∅).trace‖ ≤
      rho C ^ N * (gibbsNorm (W ∅) X + gibbsNorm (W ∅) Y) := by
  have hp := h.pos ∅ (Finset.empty_subset _)
  simpa only [star_one, one_mul, gibbsNorm_one hp] using h.pairing_difference hC 1 X 1 Y
    (by simpa only [star_one, one_mul] using hf)

/-- Gibbs norm form of the clustering bound for the ordinary product XY.
An even X†X commuting with Y suffices, so odd X and odd Y are allowed. -/
theorem Estimates.cluster_gibbs (h : Estimates W N C) (hC : 1 ≤ C) (hN : 0 < N)
    (X Y : Matrix ι ι ℂ) (hc : Commute (star X * X) Y)
    (hf : ∀ S, S ⊆ Finset.range N → S.Nonempty →
      (W S * (X * Y)).trace * (W S).trace = (W S * X).trace * (W S * Y).trace)
    (hf₂ : (W {0} * ((star X * X) * (star Y * Y))).trace * (W {0}).trace =
      (W {0} * (star X * X)).trace * (W {0} * (star Y * Y)).trace) :
    ‖(W ∅ * (X * Y)).trace / (W ∅).trace -
      ((W ∅ * X).trace / (W ∅).trace) * ((W ∅ * Y).trace / (W ∅).trace)‖ ≤
      rho (2 * C ^ 2) ^ N *
        ((C ^ 3 + 1) * gibbsNorm (W ∅) X * gibbsNorm (W ∅) Y) := by
  have hp := h.pos ∅ (Finset.empty_subset _)
  have hs := (h.replicate_estimates h).test_difference (replica_constant hC)
    ((X * Y) ⊗ₖ (1 : Matrix ι ι ℂ)) (X ⊗ₖ Y) (by
      intro S hS hn
      rw [replicate, ← covarianceTest, trace_test, sub_eq_zero]
      exact hf S hS hn)
  rw [← covarianceTest, replicate, trace_test_div, gibbsNorm_kronecker hp hp,
    gibbsNorm_kronecker hp hp, gibbsNorm_one hp, mul_one] at hs
  refine hs.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (rho_pos (replica_constant hC)).le _))
  rw [add_mul, one_mul, add_mul, mul_assoc (C ^ 3)]
  exact add_le_add_left (h.gibbsNorm_mul_le hC hN X Y hc hf₂) _

variable [Nonempty κ] {V : Finset ℕ → Matrix κ κ ℂ}

/-- Dimension-free boundary comparison with the observable size measured in
its own Gibbs state on each side. -/
theorem Estimates.compare_gibbs (h : Estimates W N C) (h' : Estimates V N C) (hC : 1 ≤ C)
    (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ)
    (hf : ∀ S, S ⊆ Finset.range N → S.Nonempty →
      (W S * X).trace / (W S).trace = (V S * Y).trace / (V S).trace) :
    ‖(W ∅ * X).trace / (W ∅).trace - (V ∅ * Y).trace / (V ∅).trace‖ ≤
      rho (2 * C ^ 2) ^ N * (gibbsNorm (W ∅) X + gibbsNorm (V ∅) Y) := by
  have hp := h.pos ∅ (Finset.empty_subset _)
  have hp' := h'.pos ∅ (Finset.empty_subset _)
  have hs := (h.replicate_estimates h').test_difference (replica_constant hC)
    (X ⊗ₖ (1 : Matrix κ κ ℂ)) ((1 : Matrix ι ι ℂ) ⊗ₖ Y) (by
      intro S hS hn
      rw [replicate, ← differenceTest, trace_differenceTest, sub_eq_zero, mul_comm (W S).trace]
      exact (div_eq_div_iff (h.pos _ hS).trace_pos.ne' (h'.pos _ hS).trace_pos.ne').mp
        (hf S hS hn))
  rwa [← differenceTest, replicate, trace_differenceTest_div hp hp', gibbsNorm_kronecker hp hp',
    gibbsNorm_kronecker hp hp', gibbsNorm_one hp, gibbsNorm_one hp', mul_one, one_mul] at hs

end Hubbard.Cut
