module

public import Hubbard.CutCore
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Tactic.Module

/-!
# A positive remainder after many cuts

A right quotient need not be Hermitian.  We pass to the similar positive
matrix before using its spectrum to obtain a Loewner-order estimate.  The
inductive estimates use differences of quotients, never norms of the inverse
of an unnormalised Gibbs weight.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

namespace Hubbard.Cut

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ℝ}
variable {A B : Matrix ι ι ℂ}

/-- The norm of the right quotient bounds the order ratio, even when the
two positive matrices fail to commute. -/
theorem le_smul_of_ratio [Nonempty ι] (hA : A.PosDef) (hB : B.PosDef)
    (h : ‖B * A⁻¹‖ ≤ C) : B ≤ C • A := by
  obtain ⟨y, hy, heq⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mp hA.isStrictlyPositive
  let v : Matrix ι ι ℂ := ↑(hy.unit⁻¹)
  have hv : v * y = 1 := hy.unit.inv_mul
  have hs : star y * star v = 1 := by rw [← star_mul, hv, star_one]
  have hv' : y * v = 1 := hy.unit.mul_inv
  have hAinv : A⁻¹ = v * star v := by
    apply Matrix.inv_eq_left_inv
    rw [heq, mul_assoc, ← mul_assoc (star v), ← star_mul, hv', star_one, one_mul, hv]
  have hp := star_left_conjugate_nonneg hB.posSemidef.nonneg v
  have hx : star v * B * v ≤ algebraMap ℝ (Matrix ι ι ℂ) C := by
    refine le_algebraMap_of_spectrum_le ?_ hp.isSelfAdjoint
    intro x hx
    by_cases hx0 : x = 0
    · exact hx0 ▸ ((norm_nonneg _).trans h)
    have hmem : x ∈ spectrum ℝ (B * A⁻¹) := by
      rw [hAinv, ← mul_assoc]
      rw [mul_assoc] at hx
      have hmem' : x ∈ spectrum ℝ (star v * (B * v)) \ {0} := ⟨hx, hx0⟩
      rw [spectrum.nonzero_mul_comm] at hmem'
      exact hmem'.1
    exact (le_abs_self x).trans (by
      rw [← Real.norm_eq_abs]
      exact (spectrum.norm_le_norm_of_mem hmem).trans h)
  have ht := star_left_conjugate_le_conjugate hx y
  rw [← mul_assoc, ← mul_assoc, hs, one_mul, mul_assoc, hv, mul_one,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, ← heq] at ht
  exact ht

/-- A small positive fraction of the cut weight can be removed. -/
theorem sub_posDef [Nonempty ι] (hA : A.PosDef) (hB : B.PosDef)
    (h : ‖B * A⁻¹‖ ≤ 2*C) (hC : 1 ≤ C) :
    (A - (delta C : ℂ) • B).PosDef := by
  have hδ := delta_pos hC
  have h₁ : 0 < 1 - delta C * (2*C) := by linarith [delta_mul_le hC]
  have h₂ := (Matrix.le_iff.mp (le_smul_of_ratio hA hB h)).smul hδ.le
  rw [Complex.coe_smul]
  have heq : A - delta C • B =
      (1 - delta C * (2*C)) • A + delta C • ((2*C) • A - B) := by module
  rw [heq]
  exact (hA.smul h₁).add_posSemidef h₂

/-- A uniform reverse quotient bound forces trace loss at each subtraction. -/
theorem trace_sub_le [Nonempty ι] (hA : A.PosDef) (hB : B.PosDef)
    (h : ‖A * B⁻¹‖ ≤ 2*C) (hC : 1 ≤ C) :
    (A - (delta C : ℂ) • B).trace.re ≤ rho C * A.trace.re := by
  have hδ := delta_pos hC
  have h₁ := (Complex.nonneg_iff.mp
    (Matrix.le_iff.mp (le_smul_of_ratio hB hA h)).trace_nonneg).1
  rw [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul,
    sub_nonneg] at h₁
  rw [Complex.coe_smul, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
    Complex.smul_re, smul_eq_mul, rho, sub_mul, one_mul]
  apply sub_le_sub_left
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 2*C)]
  calc
    _ ≤ delta C * (2*C * B.trace.re) := mul_le_mul_of_nonneg_left h₁ hδ.le
    _ = _ := by ring

private def tol (C : ℝ) : ℝ := 1 / (2*C)

private lemma tol_pos (hC : 1 ≤ C) : 0 < tol C := by
  have : 0 < C := by linarith
  unfold tol
  positivity

private lemma tol_le (hC : 1 ≤ C) : tol C ≤ C := by
  unfold tol
  rw [div_le_iff₀ (by linarith : 0 < 2*C)]
  nlinarith

private lemma delta_scale (hC : 1 ≤ C) :
    delta C * (2*C) * (3*C) ≤ tol C := by
  have : 0 < C := by linarith
  unfold delta tol
  field_simp
  norm_num

private lemma triangle (D E F : Matrix ι ι ℂ) :
    ‖D - F‖ ≤ ‖D - E‖ + ‖E - F‖ := by
  simpa only [dist_eq_norm] using dist_triangle D E F

/-- A perturbation estimate for the inverse right quotient.  The proof only
uses the two displayed inverse identities, with no series expansion. -/
private lemma reverse_bound {D D₀ E E₀ : Matrix ι ι ℂ} (hC : 1 ≤ C)
    (h : D * E = 1) (h₀ : E₀ * D₀ = 1) (hE : ‖E₀‖ ≤ C)
    (hd : ‖D - D₀‖ ≤ tol C) : ‖E‖ ≤ 2*C := by
  have hC' : 0 < C := by linarith
  have ht : C * tol C = 1/2 := by unfold tol; field_simp
  have hid : E₀ * (D - D₀) * E = E₀ - E := by
    rw [mul_sub, h₀, sub_mul, mul_assoc, h, mul_one, one_mul]
  have he : ‖E - E₀‖ ≤ 1/2 * ‖E‖ := by
    rw [norm_sub_rev, ← hid, ← ht]
    exact norm_mul_le_of_le (norm_mul_le_of_le hE hd) le_rfl
  linarith [norm_sub_norm_le E E₀]

/-- The difference of the next two quotients has a small factor on the
right.  Estimating this equation avoids a geometric series in a matrix
whose dimension grows with the volume. -/
private lemma increment {D' D E T : Matrix ι ι ℂ} {q : ℝ}
    (hC : 1 ≤ C) (hq : 0 ≤ q) (hd : ‖D - E‖ ≤ 3*C*q) (ht : ‖T‖ ≤ 2*C)
    (hid : D' - D = (delta C : ℂ) • ((D' - E) * T)) :
    ‖D' - D‖ ≤ 2 * tol C * q := by
  have hδ := delta_pos hC
  have hx : ‖D' - D‖ ≤ 1/8 * ‖D' - D‖ + tol C * q := by
    calc
      ‖D' - D‖ = delta C * ‖(D' - E) * T‖ := by
        rw [hid, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      _ ≤ delta C * ((‖D' - D‖ + 3*C*q) * (2*C)) :=
        mul_le_mul_of_nonneg_left (norm_mul_le_of_le
          ((triangle D' D E).trans (by gcongr)) ht) hδ.le
      _ = delta C * (2*C) * ‖D' - D‖ + (delta C * (2*C) * (3*C)) * q := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (delta_mul_le hC) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (delta_scale hC) hq)
  linarith [mul_nonneg (tol_pos hC).le hq]

variable {W : Finset ℕ → Matrix ι ι ℂ} {S : Finset ℕ} {N n c : ℕ}

lemma ratio_mul (h : (W S).PosDef) (c : ℕ) :
    ratio W S c * W S = W (insert c S) :=
  Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)

/-- The exact quotient identity for the subtraction at the n-th bond. -/
private lemma update_id {δ : ℝ}
    (hA : (residual δ W n S).PosDef) (hB : (residual δ W n (insert n S)).PosDef)
    (hA' : (residual δ W (n+1) S).PosDef) (c : ℕ) :
    ratio (residual δ W (n+1)) S c - ratio (residual δ W n) S c =
      (δ : ℂ) • ((ratio (residual δ W (n+1)) S c -
        ratio (residual δ W n) (insert n S) c) * ratio (residual δ W n) S n) := by
  have hid := ratio_mul (W := residual δ W (n+1)) hA' c
  rw [show residual δ W (n+1) S =
      residual δ W n S - (δ : ℂ) • residual δ W n (insert n S) from rfl,
    show residual δ W (n+1) (insert c S) =
      residual δ W n (insert c S) - (δ : ℂ) • residual δ W n (insert n (insert c S))
      from rfl, mul_sub, mul_smul_comm, Finset.insert_comm n c] at hid
  apply hA.isUnit.mul_right_cancel
  rw [sub_mul, ratio_mul hA, smul_mul_assoc, mul_assoc, ratio_mul hA,
    sub_mul, ratio_mul hB, smul_sub]
  rw [sub_eq_sub_iff_add_eq_add] at hid ⊢
  exact hid.trans (add_comm _ _)

private structure Invariant (W : Finset ℕ → Matrix ι ι ℂ) (N n : ℕ) (C : ℝ) : Prop where
  pos : ∀ S, S ⊆ Finset.range N → (residual (delta C) W n S).PosDef
  close : ∀ S, S ⊆ Finset.range N → ∀ c, c < N → n ≤ c →
    ‖ratio (residual (delta C) W n) S c - ratio W S c‖ ≤
      tol C * (1/4 : ℝ) ^ (c-n)

private lemma Invariant.close' (ih : Invariant W N n C) (hC : 1 ≤ C)
    (hS : S ⊆ Finset.range N) (hc : c < N) (hnc : n ≤ c) :
    ‖ratio (residual (delta C) W n) S c - ratio W S c‖ ≤ tol C := by
  exact (ih.close S hS c hc hnc).trans <| mul_le_of_le_one_right (tol_pos hC).le
    (pow_le_one₀ (by norm_num) (by norm_num))

private lemma Invariant.bound (ih : Invariant W N n C) (h : Estimates W N C)
    (hC : 1 ≤ C) (hS : S ⊆ Finset.range N) (hc : c < N) (hnc : n ≤ c) :
    ‖ratio (residual (delta C) W n) S c‖ ≤ 2*C := by
  linarith [norm_sub_norm_le (ratio (residual (delta C) W n) S c) (ratio W S c),
    ih.close' hC hS hc hnc, h.bound S hS c hc, tol_le hC]

private lemma Invariant.rev (ih : Invariant W N n C) (h : Estimates W N C)
    (hC : 1 ≤ C) (hS : S ⊆ Finset.range N) (hc : c < N) (hnc : n ≤ c) :
    ‖residual (delta C) W n S * (residual (delta C) W n (insert c S))⁻¹‖ ≤ 2*C := by
  have hS' := Finset.insert_subset (Finset.mem_range.mpr hc) hS
  apply reverse_bound hC _ _ (h.rev S hS c hc) (ih.close' hC hS hc hnc)
  · rw [← mul_assoc, ratio_mul (ih.pos S hS)]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (ih.pos _ hS').isUnit)
  · rw [ratio, ← mul_assoc, Matrix.nonsing_inv_mul_cancel_right _
      _ ((Matrix.isUnit_iff_isUnit_det _).mp (h.pos _ hS').isUnit)]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (h.pos _ hS).isUnit)

private lemma Invariant.change (ih : Invariant W N n C) (h : Estimates W N C)
    (hC : 1 ≤ C) (hS : S ⊆ Finset.range N) (hc : c < N) (hnc : n < c) :
    ‖ratio (residual (delta C) W n) S c - ratio (residual (delta C) W n) (insert n S) c‖ ≤
      3*C * (1/4 : ℝ) ^ (c-n) := by
  have hS' := Finset.insert_subset (Finset.mem_range.mpr (hnc.trans hc)) hS
  have hx : tol C * (1/4 : ℝ) ^ (c-n) ≤ C * (1/4 : ℝ) ^ (c-n) :=
    mul_le_mul_of_nonneg_right (tol_le hC) (by positivity)
  apply (triangle _ (ratio W S c) _).trans
  apply (add_le_add (ih.close S hS c hc hnc.le)
    (triangle _ (ratio W (insert n S) c) _)).trans
  rw [norm_sub_rev (ratio W (insert n S) c)]
  linarith [h.locality S hS c hc n hnc, ih.close _ hS' c hc hnc.le]

private theorem invariant [Nonempty ι] (h : Estimates W N C) (hC : 1 ≤ C) (hn : n ≤ N) :
    Invariant W N n C := by
  induction n with
  | zero =>
    refine ⟨h.pos, ?_⟩
    intro S _ c _ _
    change ‖ratio W S c - ratio W S c‖ ≤ _
    rw [sub_self, norm_zero]
    exact mul_nonneg (tol_pos hC).le (by positivity)
  | succ n ih =>
    have hn' : n < N := hn
    specialize ih hn'.le
    have hpos : ∀ S, S ⊆ Finset.range N → (residual (delta C) W (n+1) S).PosDef := by
      intro S hS
      exact sub_posDef (ih.pos S hS)
        (ih.pos _ (Finset.insert_subset (Finset.mem_range.mpr hn') hS))
        (ih.bound h hC hS hn' le_rfl) hC
    refine ⟨hpos, ?_⟩
    intro S hS c hc hnc
    have hlt : n < c := hnc
    have hid := update_id (ih.pos S hS)
      (ih.pos _ (Finset.insert_subset (Finset.mem_range.mpr hn') hS)) (hpos S hS) c
    have hinc := increment hC (by positivity : 0 ≤ (1/4 : ℝ) ^ (c-n))
      (ih.change h hC hS hc hlt) (ih.bound h hC hS hn' le_rfl) hid
    apply (triangle _ (ratio (residual (delta C) W n) S c) _).trans
    apply (add_le_add hinc (ih.close S hS c hc hlt.le)).trans
    rw [show c - n = c - (n+1) + 1 by omega, pow_succ]
    have hp := mul_nonneg (tol_pos hC).le (by positivity : 0 ≤ (1/4 : ℝ) ^ (c-(n+1)))
    linarith

namespace Estimates

variable [Nonempty ι]

/-- Positivity is preserved after any prefix of the sequence of cuts, even
if an arbitrary set of extra bonds has already been removed. -/
theorem residual_pos (h : Estimates W N C) (hC : 1 ≤ C)
    {n : ℕ} (hn : n ≤ N) {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    (residual (delta C) W n S).PosDef :=
  (invariant h hC hn).pos _ hS

/-- The forward quotient remains bounded for all bonds not yet processed. -/
theorem residual_bound (h : Estimates W N C) (hC : 1 ≤ C)
    {n c : ℕ} (hnc : n ≤ c) (hc : c < N) {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    ‖ratio (residual (delta C) W n) S c‖ ≤ 2*C :=
  (invariant h hC (hnc.trans hc.le)).bound h hC hS hc hnc

/-- Reverse ratio at the next bond. -/
theorem residual_rev (h : Estimates W N C) (hC : 1 ≤ C)
    {n : ℕ} (hn : n < N) {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    ‖residual (delta C) W n S * (residual (delta C) W n (insert n S))⁻¹‖ ≤ 2*C :=
  (invariant h hC hn.le).rev h hC hS hn le_rfl

/-- One step contracts the residual in matrix order, not only in trace. -/
theorem residual_step_le (h : Estimates W N C) (hC : 1 ≤ C)
    {n : ℕ} (hn : n < N) {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    residual (delta C) W (n+1) S ≤ rho C • residual (delta C) W n S := by
  have hq := le_smul_of_ratio
    (h.residual_pos hC hn.le (Finset.insert_subset (Finset.mem_range.mpr hn) hS))
    (h.residual_pos hC hn.le hS) (h.residual_rev hC hn hS)
  have hδ := delta_pos hC
  have hp : 0 < 2*C := by linarith
  have hle := ((Matrix.le_iff.mp hq).smul (div_pos hδ hp).le).nonneg
  rw [smul_sub, smul_smul, div_mul_cancel₀ _ hp.ne', sub_nonneg] at hle
  rw [residual, Complex.coe_smul, rho, sub_smul, one_smul]
  exact sub_le_sub_left hle _

/-- Uniform exponential decay of the positive residual in matrix order. -/
theorem residual_le (h : Estimates W N C) (hC : 1 ≤ C)
    {n : ℕ} (hn : n ≤ N) {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    residual (delta C) W n S ≤ (rho C)^n • W S := by
  induction n with
  | zero => simp [residual]
  | succ n ih =>
    have hn' : n < N := hn
    have hle := ((Matrix.le_iff.mp (ih hn'.le)).smul (rho_pos hC).le).nonneg
    rw [smul_sub, smul_smul, ← pow_succ', sub_nonneg] at hle
    exact (h.residual_step_le hC hn' hS).trans hle

theorem residual_trace_le (h : Estimates W N C) (hC : 1 ≤ C)
    {n : ℕ} (hn : n ≤ N) {S : Finset ℕ} (hS : S ⊆ Finset.range N) :
    (residual (delta C) W n S).trace.re ≤ (rho C)^n * (W S).trace.re := by
  have ht := (Complex.nonneg_iff.mp
    (Matrix.le_iff.mp (h.residual_le hC hn hS)).trace_nonneg).1
  rwa [Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re,
    smul_eq_mul, sub_nonneg] at ht

/-- The expansion after all N subtractions has a positive exponentially
small remainder with a decay factor depending only on C. -/
theorem decay (h : Estimates W N C) (hC : 1 ≤ C) : Decay W N C :=
  ⟨h.residual_pos hC le_rfl (Finset.empty_subset _),
    h.residual_trace_le hC le_rfl (Finset.empty_subset _)⟩

end Estimates

end Hubbard.Cut
