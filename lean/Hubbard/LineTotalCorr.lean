module

public import Hubbard.LineCurrentClustering
public import Hubbard.GreenKubo
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The spatial sum commutes with the Green–Kubo time integral

The weights are uniformly summable on the full interval between zero
and the prescribed time. The orientation of the integral is retained,
so all the statements also hold at negative times.
-/

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory intervalIntegral
namespace Hubbard.Line

variable (p : Model) (q : Channel)

theorem dbl_kernel {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    dbl f t = ∫ s in (0:ℝ)..t, (t-s)*f s := by
  rw [dbl, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
    ((hf.const_mul t).intervalIntegrable _ _)
    ((show Continuous fun s => s * f s from continuous_id.mul hf).intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun _ _ => (sub_mul ..).symm

private theorem uIoc_bounds {s t : ℝ} (hs : s ∈ Set.uIoc 0 t) :
    |s| ≤ |t| ∧ |t-s| ≤ |t| := by
  rcases Set.mem_uIoc.mp hs with h|h
  · rw [abs_of_nonneg h.1.le, abs_of_nonneg (h.1.le.trans h.2),
      abs_of_nonneg (sub_nonneg.mpr h.2)]
    exact ⟨h.2, sub_le_self _ h.1.le⟩
  · rw [abs_of_nonpos h.2, abs_of_nonpos (h.1.le.trans h.2),
      abs_of_nonpos (sub_nonpos.mpr h.1.le)]
    constructor <;> linarith

theorem continuous_currentCorr_re (x : ℤ) :
    Continuous (fun s => (currentCorr p q x s).re) :=
  Complex.continuous_re.comp (continuous_currentCorr p q x)

/-- Uniform domination by the triangular time kernel on the entire
integration interval. -/
theorem current_kernel_bound (t : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℤ, ∀ s ∈ Set.uIoc 0 t,
      ‖(t-s) * (currentCorr p q x s).re‖ ≤ |t| * (A * Real.exp (-xi p * |(x:ℝ)|)) := by
  obtain ⟨A,hA,h⟩ := currentCorr_cluster p q |t|
  refine ⟨A,hA,fun x s hs => ?_⟩
  have hb := uIoc_bounds hs
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul hb.2 ((Complex.abs_re_le_norm _).trans (h x s hb.1))
    (abs_nonneg _) (abs_nonneg _)

/-- The spatial sum and time integral may be exchanged by dominated
convergence. No assumed Green–Kubo relation is used. -/
theorem hasSum_dbl_totalCorr (t : ℝ) :
    HasSum (fun x : ℤ => dbl (fun s => (currentCorr p q x s).re) t) (dbl (totalCorr p q) t) := by
  obtain ⟨A,_,h⟩ := current_kernel_bound p q t
  simp_rw [dbl_kernel (continuous_currentCorr_re p q _), dbl_kernel (continuous_totalCorr p q)]
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun x _ => |t| * (A * Real.exp (-xi p * |(x:ℝ)|))) ?_ ?_ ?_ ?_ ?_
  · intro x
    exact ((continuous_const.sub continuous_id).mul
      (continuous_currentCorr_re p q x)).aestronglyMeasurable
  · exact fun x => Eventually.of_forall (h x)
  · exact Eventually.of_forall fun _ _ =>
      ((summable_exp_int (xi_pos p)).mul_left A).mul_left |t|
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun s _ => (summable_currentCorr_re p q s).hasSum.mul_left (t-s)

theorem summable_dbl_currentCorr (t : ℝ) :
    Summable (fun x : ℤ => dbl (fun s => (currentCorr p q x s).re) t) :=
  (hasSum_dbl_totalCorr p q t).summable

theorem dbl_totalCorr_eq_tsum (t : ℝ) :
    dbl (totalCorr p q) t = ∑' x : ℤ, dbl (fun s => (currentCorr p q x s).re) t :=
  (hasSum_dbl_totalCorr p q t).tsum_eq.symm

theorem dbl_currentCorr_cluster (t : ℝ) :
    ∃ C : ℝ, ∀ x : ℤ, ‖dbl (fun s => (currentCorr p q x s).re) t‖ ≤
      C * Real.exp (-xi p * |(x:ℝ)|) := by
  obtain ⟨A,_,h⟩ := current_kernel_bound p q t
  refine ⟨|t|^2 * A, fun x => ?_⟩
  rw [dbl_kernel (continuous_currentCorr_re p q x)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (h x)).trans ?_
  rw [sub_zero]
  exact le_of_eq (by ring)

theorem summable_pow_dbl_currentCorr (k : ℕ) (t : ℝ) :
    Summable (fun x : ℤ => (x:ℝ)^k * dbl (fun s => (currentCorr p q x s).re) t) := by
  obtain ⟨C,h⟩ := dbl_currentCorr_cluster p q t
  refine Summable.of_norm_bounded ((summable_pow_exp_int k (xi_pos p)).mul_left C) ?_
  intro x
  rw [norm_mul, norm_pow, Real.norm_eq_abs, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h x) (by positivity)

theorem summable_sq_dbl_currentCorr (t : ℝ) :
    Summable (fun x : ℤ => (x:ℝ)^2 * dbl (fun s => (currentCorr p q x s).re) t) :=
  summable_pow_dbl_currentCorr p q 2 t

end Hubbard.Line
