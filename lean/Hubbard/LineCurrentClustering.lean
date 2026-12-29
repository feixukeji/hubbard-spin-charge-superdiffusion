module

public import Hubbard.LineLocalClustering
public import Hubbard.LineContinuity
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Clustering and spatial summability of the equilibrium current

The current has exactly zero mean. Its ordinary correlations thus have
the same bounds as the connected ones. All spatial polynomial moments
of the complex-time current correlation converge normally on compact disks.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Hubbard.Line

theorem summable_pow_exp_int (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun x : ℤ => |(x:ℝ)| ^ k * Real.exp (-c * |(x:ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [abs_of_nonneg] using Real.summable_pow_mul_exp_neg_nat_mul k hc

theorem summable_exp_int {c : ℝ} (hc : 0 < c) :
    Summable (fun x : ℤ => Real.exp (-c * |(x:ℝ)|)) := by
  simpa using summable_pow_exp_int 0 hc

variable (p : Model) (q : Channel)

/-- Entire continuation of the two-current function. -/
def currentCorrC (x : ℤ) (z : ℂ) : ℂ :=
  state p (currentOp q 0 * localOrbit p (currentAt_local q x) z)

theorem entire_currentCorrC (x : ℤ) : Differentiable ℂ (currentCorrC p q x) :=
  (state p).differentiable.comp ((differentiable_const (currentOp q 0)).mul
    ((currentAt_local q x).entire_localOrbit p))

@[simp] theorem currentCorrC_real (x : ℤ) (t : ℝ) :
    currentCorrC p q x t = currentCorr p q x t := by
  rw [currentCorrC, localOrbit_real]
  rfl

theorem currentCorrC_cluster (T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℤ, ∀ z : ℂ, ‖z‖ ≤ T →
      ‖currentCorrC p q x z‖ ≤ A * Real.exp (-xi p * |(x:ℝ)|) := by
  obtain ⟨A,hA,h⟩ := (currentAt_local q 0).cluster_localOrbit p (currentAt_local q 0) T
  refine ⟨A,hA,fun x z hz => ?_⟩
  have ht : translate x (localOrbit p (currentAt_local q 0) z) =
      localOrbit p (currentAt_local q x) z := by
    have ht' := currentAt_translates q 0 x
    rw [zero_add] at ht'
    exact translate_act p ht' (currentAt_local _ _) (currentAt_local _ _) _
  have hh := h x z hz
  rw [ht, show ofQuasi (currentAt_local q 0).quasi = currentOp q 0 from rfl,
    state_currentOp, zero_mul, sub_zero] at hh
  exact hh

theorem currentCorr_cluster (T : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℤ, ∀ t : ℝ, |t| ≤ T →
      ‖currentCorr p q x t‖ ≤ A * Real.exp (-xi p * |(x:ℝ)|) := by
  obtain ⟨A,hA,h⟩ := currentCorrC_cluster p q T
  refine ⟨A,hA,fun x t ht => ?_⟩
  simpa only [currentCorrC_real] using h x t (by simpa using ht)

/-- A single summable upper bound on any bounded real time interval. -/
theorem currentCorr_dominated (T : ℝ) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ x : ℤ, ∀ t : ℝ, |t| ≤ T → ‖currentCorr p q x t‖ ≤ g x := by
  obtain ⟨A,_,h⟩ := currentCorr_cluster p q T
  exact ⟨_,(summable_exp_int (xi_pos p)).mul_left A,h⟩

theorem summable_currentCorr (t : ℝ) : Summable (fun x : ℤ => currentCorr p q x t) := by
  obtain ⟨g,hg,h⟩ := currentCorr_dominated p q |t|
  exact Summable.of_norm_bounded hg (fun x => h x t le_rfl)

theorem summable_currentCorr_re (t : ℝ) : Summable (fun x : ℤ => (currentCorr p q x t).re) :=
  Summable.of_norm_bounded (summable_currentCorr p q t).norm fun _ => by
    rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _

/-- Spatial integral per unit length of the real current correlation. -/
def totalCorr (t : ℝ) : ℝ := ∑' x : ℤ, (currentCorr p q x t).re

theorem continuous_totalCorr : Continuous (totalCorr p q) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨g,hg,h⟩ := currentCorr_dominated p q (|t|+1)
  have hc : ContinuousOn (totalCorr p q) {s | |s| < |t|+1} := by
    refine continuousOn_tsum (f := fun x s => (currentCorr p q x s).re)
      (fun x => (Complex.continuous_re.comp (continuous_currentCorr p q x)).continuousOn) hg ?_
    intro x s hs
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (h x s (le_of_lt hs))
  exact hc.continuousAt (continuous_abs.continuousAt.preimage_mem_nhds
    (gt_mem_nhds (show |t| < |t| + 1 by linarith)))

/-- Uniform domination of all spatial moments on every compact time disk. -/
theorem currentCorrC_moment_bound (k : ℕ) (T : ℝ) :
    ∃ g : ℤ → ℝ, Summable g ∧ ∀ x : ℤ, ∀ z : ℂ, ‖z‖ ≤ T →
      ‖(x:ℂ)^k * currentCorrC p q x z‖ ≤ g x := by
  obtain ⟨A,_,h⟩ := currentCorrC_cluster p q T
  refine ⟨_, (summable_pow_exp_int k (xi_pos p)).mul_left A, ?_⟩
  intro x z hz
  rw [norm_mul, norm_pow, Complex.norm_intCast, mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (h x z hz) (by positivity)

theorem summable_currentCorrC_moment (k : ℕ) (z : ℂ) :
    Summable (fun x : ℤ => (x:ℂ)^k * currentCorrC p q x z) := by
  obtain ⟨g,hg,h⟩ := currentCorrC_moment_bound p q k ‖z‖
  exact Summable.of_norm_bounded hg (fun x => h x z le_rfl)

theorem summable_currentCorr_moment (k : ℕ) (t : ℝ) :
    Summable (fun x : ℤ => (x:ℂ)^k * currentCorr p q x t) := by
  simpa only [currentCorrC_real] using summable_currentCorrC_moment p q k t

theorem entire_currentCorrC_moment (k : ℕ) :
    Differentiable ℂ (fun z => ∑' x : ℤ, (x:ℂ)^k * currentCorrC p q x z) := by
  intro z
  obtain ⟨g,hg,h⟩ := currentCorrC_moment_bound p q k (‖z‖+1)
  have hu : IsOpen {w : ℂ | ‖w‖ < ‖z‖+1} := isOpen_lt continuous_norm continuous_const
  have hd := Complex.differentiableOn_tsum_of_summable_norm hg
    (fun x => ((entire_currentCorrC p q x).const_mul ((x:ℂ)^k)).differentiableOn)
    hu (fun x w hw => h x w (le_of_lt hw))
  exact hd.differentiableAt (hu.mem_nhds (show ‖z‖ < ‖z‖+1 by linarith))

theorem hasSum_deriv_currentCorrC_moment (k : ℕ) (z : ℂ) :
    HasSum (fun x : ℤ => deriv (fun w => (x:ℂ)^k * currentCorrC p q x w) z)
      (deriv (fun w => ∑' x : ℤ, (x:ℂ)^k * currentCorrC p q x w) z) := by
  obtain ⟨g,hg,h⟩ := currentCorrC_moment_bound p q k (‖z‖+1)
  have hu : IsOpen {w : ℂ | ‖w‖ < ‖z‖+1} := isOpen_lt continuous_norm continuous_const
  exact Complex.hasSum_deriv_of_summable_norm hg
    (fun x => ((entire_currentCorrC p q x).const_mul ((x:ℂ)^k)).differentiableOn)
    hu (fun x w hw => h x w (le_of_lt hw)) (show ‖z‖ < ‖z‖+1 by linarith)

end Hubbard.Line
