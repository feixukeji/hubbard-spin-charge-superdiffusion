module

public import Hubbard.CutCore
public import Hubbard.TraceBound

/-!
# Covariance and boundary estimates by two replicas of a cut family

Replace weights W and V by W ⊗ V. A covariance numerator, or the numerator of
a difference of expectations, is linear in this new weight. If a single cut
gives independence or equality, respectively, all nonempty cut contributions
vanish. The residual alone therefore bounds the original numerator.

No commutativity between cut and uncut Hamiltonians is used.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder Matrix Kronecker Matrix.Norms.L2Operator
namespace Hubbard.Cut

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def leftCopy : Matrix ι ι ℂ →⋆ₙₐ[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix κ κ ℂ)
  map_zero' := Matrix.zero_kronecker _
  map_add' A B := Matrix.add_kronecker A B _
  map_smul' c A := Matrix.smul_kronecker c A _
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_star' A := by simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

private def rightCopy : Matrix κ κ ℂ →⋆ₙₐ[ℂ] Matrix (ι × κ) (ι × κ) ℂ where
  toFun A := (1 : Matrix ι ι ℂ) ⊗ₖ A
  map_zero' := Matrix.kronecker_zero _
  map_add' A B := Matrix.kronecker_add _ A B
  map_smul' c A := Matrix.kronecker_smul c _ A
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_star' A := by simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one]

private lemma tensor_eq (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    A ⊗ₖ B = leftCopy A * rightCopy B := by
  change A ⊗ₖ B = A ⊗ₖ (1 : Matrix κ κ ℂ) * (1 : Matrix ι ι ℂ) ⊗ₖ B
  rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]

/-- Dimension-independent tensor estimate for the Hilbert space operator norm. -/
lemma norm_kronecker_le (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  rw [tensor_eq]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (NonUnitalStarAlgHom.norm_apply_le leftCopy A)
      (NonUnitalStarAlgHom.norm_apply_le rightCopy B) (norm_nonneg _) (norm_nonneg _))

lemma norm_kronecker_sub_le (A A' : Matrix ι ι ℂ) (B B' : Matrix κ κ ℂ) :
    ‖A ⊗ₖ B - A' ⊗ₖ B'‖ ≤ ‖A - A'‖ * ‖B‖ + ‖A'‖ * ‖B - B'‖ := by
  have e : A ⊗ₖ B - A' ⊗ₖ B' = (A - A') ⊗ₖ B + A' ⊗ₖ (B - B') := by
    rw [tensor_eq, tensor_eq, tensor_eq, tensor_eq, map_sub, map_sub, sub_mul, mul_sub,
      sub_add_sub_cancel]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_kronecker_le _ _) (norm_kronecker_le _ _))

lemma inv_kronecker {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosDef) (hB : B.PosDef) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.mul_kronecker_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit),
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit),
      Matrix.one_kronecker_one]

/-- Independent replicas with synchronised cuts in possibly different boxes. -/
def replicate (W : Finset ℕ → Matrix ι ι ℂ) (V : Finset ℕ → Matrix κ κ ℂ)
    (S : Finset ℕ) : Matrix (ι × κ) (ι × κ) ℂ := (W S) ⊗ₖ (V S)

variable {W : Finset ℕ → Matrix ι ι ℂ} {V : Finset ℕ → Matrix κ κ ℂ} {N : ℕ} {C : ℝ}

lemma ratio_replicate (S : Finset ℕ) (hp : (W S).PosDef) (hp' : (V S).PosDef) (c : ℕ) :
    ratio (replicate W V) S c = (ratio W S c) ⊗ₖ (ratio V S c) := by
  rw [ratio, ratio, ratio, replicate, replicate, inv_kronecker hp hp', Matrix.mul_kronecker_mul]

private lemma norm_double_le {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (h : ‖A‖ ≤ C) (h' : ‖B‖ ≤ C) :
    ‖A ⊗ₖ B‖ ≤ 2 * C ^ 2 := by
  calc
    _ ≤ ‖A‖ * ‖B‖ := norm_kronecker_le _ _
    _ ≤ C * C := mul_le_mul h h' (norm_nonneg _) ((norm_nonneg _).trans h)
    _ ≤ 2 * C ^ 2 := by nlinarith [sq_nonneg C]

/-- Comparing two copies introduces a factor of two and squares the single-copy
constant. Neither the length of the chain nor the matrix dimension enters. -/
theorem Estimates.replicate_estimates (h : Estimates W N C) (h' : Estimates V N C) :
    Estimates (replicate W V) N (2 * C ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S hS
    exact (h.pos S hS).kronecker (h'.pos S hS)
  · intro S hS c hc
    rw [ratio_replicate S (h.pos S hS) (h'.pos S hS)]
    exact norm_double_le (h.bound S hS c hc) (h'.bound S hS c hc)
  · intro S hS c hc
    have hi : insert c S ⊆ Finset.range N :=
      Finset.insert_subset (Finset.mem_range.mpr hc) hS
    rw [replicate, replicate, inv_kronecker (h.pos _ hi) (h'.pos _ hi), ← Matrix.mul_kronecker_mul]
    exact norm_double_le (h.rev S hS c hc) (h'.rev S hS c hc)
  · intro S hS c hc n hn
    have hi : insert n S ⊆ Finset.range N :=
      Finset.insert_subset (Finset.mem_range.mpr (hn.trans hc)) hS
    rw [ratio_replicate S (h.pos S hS) (h'.pos S hS), ratio_replicate _ (h.pos _ hi) (h'.pos _ hi)]
    have hB := h'.bound S hS c hc
    have hA' := h.bound _ hi c hc
    have hd := h.locality S hS c hc n hn
    have hd' := h'.locality S hS c hc n hn
    have hC : 0 ≤ C := (norm_nonneg _).trans hB
    refine (norm_kronecker_sub_le _ _ _ _).trans ?_
    refine (add_le_add (mul_le_mul hd hB (norm_nonneg _) (by positivity))
        (mul_le_mul hA' hd' (norm_nonneg _) hC)).trans ?_
    exact le_of_eq (by ring)
/-- If the trace against an observable vanishes whenever any cut is present,
it is unchanged by all residual subtractions. -/
theorem trace_residual_eq (δ : ℝ) (X : Matrix ι ι ℂ)
    (hf : ∀ S, S ⊆ Finset.range N → S.Nonempty → (W S * X).trace = 0)
    (n : ℕ) (hn : n ≤ N) (S : Finset ℕ) (hS : S ⊆ Finset.range N) :
    (residual δ W n S * X).trace = (W S * X).trace := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    have hi : insert n S ⊆ Finset.range N :=
      Finset.insert_subset (Finset.mem_range.mpr hn) hS
    rw [residual, sub_mul, smul_mul_assoc, Matrix.trace_sub, Matrix.trace_smul,
      ih (Nat.le_of_succ_le hn) S hS, ih (Nat.le_of_succ_le hn) _ hi,
      hf _ hi (Finset.insert_nonempty _ _), smul_zero, sub_zero]

/-- On two independent replicas this observable represents the covariance. -/
def covarianceTest (X Y : Matrix ι ι ℂ) : Matrix (ι × ι) (ι × ι) ℂ :=
  (X * Y) ⊗ₖ (1 : Matrix ι ι ℂ) - X ⊗ₖ Y

lemma trace_test (A X Y : Matrix ι ι ℂ) :
    (A ⊗ₖ A * covarianceTest X Y).trace =
      (A * (X * Y)).trace * A.trace - (A * X).trace * (A * Y).trace := by
  rw [covarianceTest, mul_sub, Matrix.trace_sub, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker, Matrix.trace_kronecker, mul_one]

lemma norm_test_le (X Y : Matrix ι ι ℂ) : ‖covarianceTest X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  have hh : ‖(X * Y) ⊗ₖ (1 : Matrix ι ι ℂ)‖ ≤ ‖X‖ * ‖Y‖ :=
    (NonUnitalStarAlgHom.norm_apply_le (leftCopy (κ := ι)) (X * Y)).trans (norm_mul_le _ _)
  rw [covarianceTest, mul_assoc, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add hh (norm_kronecker_le _ _))

/-- A linear test which is zero after every nonempty cut has small expectation. -/
theorem Decay.test_le (hd : Decay W N C) (hC : 1 ≤ C)
    (X : Matrix ι ι ℂ) (hf : ∀ S, S ⊆ Finset.range N → S.Nonempty → (W S * X).trace = 0) :
    ‖(W ∅ * X).trace / (W ∅).trace‖ ≤ rho C ^ N * ‖X‖ := by
  have hr := rho_pos hC
  by_cases hz : (W ∅).trace = 0
  · rw [hz, div_zero, norm_zero]
    positivity
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hz),
    ← trace_residual_eq (delta C) X hf N le_rfl ∅ (Finset.empty_subset _)]
  exact (norm_trace_mul_le hd.1 X).trans <| calc
    _ ≤ rho C ^ N * ‖(W ∅).trace‖ * ‖X‖ :=
      mul_le_mul_of_nonneg_right (hd.2.trans
        (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity))) (norm_nonneg _)
    _ = _ := mul_right_comm _ _ _

lemma trace_test_div (A X Y : Matrix ι ι ℂ) :
    (A ⊗ₖ A * covarianceTest X Y).trace / (A ⊗ₖ A).trace =
      (A * (X * Y)).trace / A.trace - ((A * X).trace / A.trace) * ((A * Y).trace / A.trace) := by
  rw [trace_test, Matrix.trace_kronecker, sub_div, div_mul_div_comm]
  by_cases hz : A.trace = 0
  · simp [hz]
  rw [mul_div_mul_right _ _ hz]

lemma replica_constant (hC : 1 ≤ C) : 1 ≤ 2 * C ^ 2 := by nlinarith

/-- Covariance bound from a decaying residual on the product space. The premise
`hf` is an exact finite-matrix factorisation at a cut, not a decay bound. -/
theorem cluster_of_decay (hd : Decay (replicate W W) N (2 * C ^ 2)) (hC : 1 ≤ C)
    (X Y : Matrix ι ι ℂ)
    (hf : ∀ S, S ⊆ Finset.range N → S.Nonempty →
      (W S * (X * Y)).trace * (W S).trace = (W S * X).trace * (W S * Y).trace) :
    ‖(W ∅ * (X * Y)).trace / (W ∅).trace -
      ((W ∅ * X).trace / (W ∅).trace) * ((W ∅ * Y).trace / (W ∅).trace)‖ ≤
      rho (2 * C ^ 2) ^ N * (2 * ‖X‖ * ‖Y‖) := by
  rw [← trace_test_div]
  have hr := rho_pos (replica_constant hC)
  refine (hd.test_le (replica_constant hC) (covarianceTest X Y) ?_).trans
    (mul_le_mul_of_nonneg_left (norm_test_le X Y) (by positivity))
  intro S hs hn
  rw [replicate, trace_test, sub_eq_zero]
  exact hf S hs hn


/-- On two different boxes this represents the difference of expectations. -/
def differenceTest (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  X ⊗ₖ (1 : Matrix κ κ ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ Y

lemma norm_differenceTest_le (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    ‖differenceTest X Y‖ ≤ ‖X‖ + ‖Y‖ :=
  (norm_sub_le _ _).trans (add_le_add
    (NonUnitalStarAlgHom.norm_apply_le (leftCopy (κ := κ)) X)
    (NonUnitalStarAlgHom.norm_apply_le (rightCopy (ι := ι)) Y))

lemma trace_differenceTest (A X : Matrix ι ι ℂ) (B Y : Matrix κ κ ℂ) :
    (A ⊗ₖ B * differenceTest X Y).trace =
      (A * X).trace * B.trace - A.trace * (B * Y).trace := by
  rw [differenceTest, mul_sub, Matrix.trace_sub, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, Matrix.trace_kronecker, mul_one, mul_one]

variable [Nonempty ι] [Nonempty κ]

lemma trace_differenceTest_div {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    (A ⊗ₖ B * differenceTest X Y).trace / (A ⊗ₖ B).trace =
      (A * X).trace / A.trace - (B * Y).trace / B.trace := by
  rw [trace_differenceTest, Matrix.trace_kronecker, sub_div, mul_div_mul_right _ _ hB.trace_pos.ne',
    mul_div_mul_left _ _ hA.trace_pos.ne']

/-- If every nonempty cut makes the two normalised expectations identical, the
original discrepancy is controlled by the trace of the uncut residual. -/
theorem compare_of_decay (hd : Decay (replicate W V) N (2 * C ^ 2)) (hC : 1 ≤ C)
    (hW : ∀ S, S ⊆ Finset.range N → (W S).PosDef)
    (hV : ∀ S, S ⊆ Finset.range N → (V S).PosDef)
    (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ)
    (hf : ∀ S, S ⊆ Finset.range N → S.Nonempty →
      (W S * X).trace / (W S).trace = (V S * Y).trace / (V S).trace) :
    ‖(W ∅ * X).trace / (W ∅).trace - (V ∅ * Y).trace / (V ∅).trace‖ ≤
      rho (2 * C ^ 2) ^ N * (‖X‖ + ‖Y‖) := by
  rw [← trace_differenceTest_div (hW _ (Finset.empty_subset _)) (hV _ (Finset.empty_subset _))]
  have hr := rho_pos (replica_constant hC)
  refine (hd.test_le (replica_constant hC) (differenceTest X Y) ?_).trans
    (mul_le_mul_of_nonneg_left (norm_differenceTest_le X Y) (by positivity))
  intro S hs hn
  rw [replicate, trace_differenceTest, sub_eq_zero, mul_comm (W S).trace]
  exact (div_eq_div_iff (hW _ hs).trace_pos.ne' (hV _ hs).trace_pos.ne').mp (hf S hs hn)

end Hubbard.Cut
