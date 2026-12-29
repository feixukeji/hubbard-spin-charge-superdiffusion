module

public import Hubbard.GevreyStep
public import Hubbard.CubicKernel

/-!
# An explicit even Gevrey-2 cutoff for the cubic primitive

On [1,2] the value is the integral of the normalized bump up to 2−x.
The sum of two translated steps is smooth through both junctions.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic
open Hubbard.Gevrey

def gevreyCutoff (x : ℝ) := -1 + (step (2+x) + step (2-x))

theorem gevreyCutoff_even (x : ℝ) : gevreyCutoff (-x) = gevreyCutoff x := by
  simp only [gevreyCutoff, ← sub_eq_add_neg, sub_neg_eq_add]
  rw [add_comm (step _)]

theorem gevreyCutoff_eq (x : ℝ) : gevreyCutoff x = step (2-|x|) := by
  rcases le_total 0 x with hx | hx
  · rw [gevreyCutoff, abs_of_nonneg hx, step_one (show 1 ≤ 2+x by linarith)]
    ring
  · rw [gevreyCutoff, abs_of_nonpos hx, step_one (show 1 ≤ 2-x by linarith), sub_neg_eq_add]
    ring

theorem gevreyCutoff_nonneg (x : ℝ) : 0 ≤ gevreyCutoff x := by
  rw [gevreyCutoff_eq]
  exact (step_mem _).1

theorem gevreyCutoff_cutoff : Cutoff gevreyCutoff where
  even := gevreyCutoff_even
  plateau x hx := by rw [gevreyCutoff_eq, step_one (by linarith)]
  outside x hx := by rw [gevreyCutoff_eq, step_zero (by linarith)]
  bounded x := by
    rw [abs_of_nonneg (gevreyCutoff_nonneg _), gevreyCutoff_eq]
    exact (step_mem _).2

private theorem step_plus : ContDiff ℝ ∞ (fun x => step (2+x)) :=
  step_smooth.comp (contDiff_const.add contDiff_id)

private theorem step_minus : ContDiff ℝ ∞ (fun x => step (2-x)) :=
  step_smooth.comp (contDiff_const.sub contDiff_id)

theorem gevreyCutoff_smooth : ContDiff ℝ ∞ gevreyCutoff :=
  contDiff_const.add (step_plus.add step_minus)

theorem gevreyCutoff_deriv (n : ℕ) (x : ℝ) :
    |iteratedDeriv (n+1) gevreyCutoff x| ≤
      (2 / area) * 16^n * (n.factorial:ℝ)^2 := by
  unfold gevreyCutoff
  rw [iteratedDeriv_const_add (Nat.succ_pos n),
    iteratedDeriv_fun_add (contDiff_infty.mp step_plus _).contDiffAt
      (contDiff_infty.mp step_minus _).contDiffAt]
  simp only [iteratedDeriv_comp_const_add, iteratedDeriv_comp_const_sub, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact (add_le_add (step_deriv_le n _) (step_deriv_le n _)).trans_eq (by ring)

theorem gevreyCutoff_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (x : ℝ),
      |iteratedDeriv n gevreyCutoff x| ≤ C^(n+1) * (n.factorial : ℝ)^2 := by
  let C := max 16 (2 / area)
  have hc : 16 ≤ C := le_max_left _ _
  have hc' : 1 ≤ C := by linarith
  refine ⟨C, hc', ?_⟩
  rintro (_ | n) x
  · simpa using (gevreyCutoff_cutoff.bounded x).trans hc'
  refine (gevreyCutoff_deriv n x).trans ?_
  rw [pow_succ C (n+1), pow_succ C n, mul_comm (C^n)]
  have hp : 0 ≤ 2 / area := div_nonneg (by norm_num) area_pos.le
  have hle : (2 / area) * 16^n ≤ C * C^n := by gcongr; exact le_max_right _ _
  exact mul_le_mul (hle.trans (le_mul_of_one_le_right (by positivity) hc'))
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ n)) _)
    (by positivity) (by positivity)

theorem exists_gevrey_cutoff :
    ∃ θ : ℝ → ℝ, Cutoff θ ∧ ContDiff ℝ ∞ θ ∧ (∀ x, 0 ≤ θ x) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : ℕ) (x : ℝ),
        |iteratedDeriv n θ x| ≤ C^(n+1) * (n.factorial : ℝ)^2 :=
  ⟨gevreyCutoff, gevreyCutoff_cutoff, gevreyCutoff_smooth, gevreyCutoff_nonneg,
    gevreyCutoff_bound⟩

end Hubbard.Line.Cubic
