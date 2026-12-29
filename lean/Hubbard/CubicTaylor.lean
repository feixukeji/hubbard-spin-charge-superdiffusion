module

public import Hubbard.CubicDerivativeCost
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Taylor estimates in the shifted lattice norm

Test the finite vector of sampled values against its own increment.
The mean-value theorem applies to this scalar pairing with a common
time parameter. Using a different intermediate point in every sample
would lose control by the shifted grid norm.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

theorem sum_diff_sq {α : Type} (s : Finset α) (F D : ℝ → α → ℝ) (a b : ℝ)
    {M : ℝ} (hm : 0 ≤ M) (hd : ∀ t i, HasDerivAt (fun u => F u i) (D t i) t)
    (h : ∀ t ∈ Set.uIcc a b, (∑ i ∈ s, D t i ^ 2) ≤ M ^ 2) :
    (∑ i ∈ s, (F b i - F a i)^2) ≤ (|b-a| * M)^2 := by
  let v := fun i => F b i - F a i
  let R := ∑ i ∈ s, (v i)^2
  let g := fun t => ∑ i ∈ s, v i * F t i
  let dg := fun t => ∑ i ∈ s, v i * D t i
  have hg (t : ℝ) : HasDerivAt g (dg t) t :=
    HasDerivAt.fun_sum (A := fun i u => v i * F u i)
      (fun i _ => (hd t i).const_mul (v i))
  have hr : 0 ≤ R := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hb (t : ℝ) (ht : t ∈ Set.uIcc a b) : ‖dg t‖ ≤ Real.sqrt R * M := by
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    apply abs_le_of_sq_le_sq' _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hr]
    exact (Finset.sum_mul_sq_le_sq_mul_sq s v (D t)).trans
      (mul_le_mul_of_nonneg_left (h t ht) hr)
  have he : g b - g a = R := by
    unfold g R
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [v]; ring)
  have hi := (convex_uIcc (𝕜 := ℝ) a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hg t).hasDerivWithinAt) hb Set.left_mem_uIcc Set.right_mem_uIcc
  rw [he,Real.norm_eq_abs,abs_of_nonneg hr,Real.norm_eq_abs] at hi
  change R ≤ _
  rcases hr.eq_or_lt with hz | hp
  · rw [← hz]; exact sq_nonneg _
  have hh : Real.sqrt R ≤ |b-a| * M := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hp)
    rw [← sq,Real.sq_sqrt hr]
    exact hi.trans_eq (by ring)
  exact (Real.sqrt_le_iff.mp hh).2

variable {ι : Type} {a : ι} {f : (ι → ℝ) → ℝ} {M : ℝ}

theorem GridBound.shift (h : GridBound a f M) (v : ι → ℝ) :
    GridBound a (fun x => f (x + v)) M := by
  refine ⟨h.nonneg,fun s hs ξ => ?_⟩
  have he (x : ι → ℤ) : sample x ξ + v = sample x (ξ+v) := by
    ext i
    simp [sample,add_assoc]
  simp_rw [he]
  exact h.bound s hs _

theorem grid_diff_path (a : ι) (F D : ℝ → (ι → ℝ) → ℝ) (r : ℝ)
    (hd : ∀ t x, HasDerivAt (fun u => F u x) (D t x) t)
    (h : ∀ t ∈ Set.uIcc 0 r, GridBound a (D t) M) :
    GridBound a (fun x => F r x - F 0 x) (|r| * M) := by
  have hm := (h 0 Set.left_mem_uIcc).nonneg
  refine ⟨by positivity,fun s hs ξ => ?_⟩
  simpa only [sub_zero] using sum_diff_sq s (fun u i => F u (sample i ξ))
    (fun u i => D u (sample i ξ)) 0 r hm (fun t i => hd t (sample i ξ))
    (fun t ht => (h t ht).bound s hs ξ)

variable [Fintype ι] [DecidableEq ι]

def stepCoord (i : ι) (r : ℝ) (x : ι → ℝ) := x + r • Pi.single i (1:ℝ)

omit [Fintype ι] in
@[simp] theorem stepCoord_zero (i : ι) (x : ι → ℝ) : stepCoord i 0 x = x := by
  simp [stepCoord]

theorem stepCoord_deriv (hf : ContDiff ℝ ∞ f) (i : ι) (x : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u => f (stepCoord i u x)) (partialAt i f (stepCoord i t x)) t := by
  have hh := (((hasDerivAt_id' t).smul_const (Pi.single i (1:ℝ))).const_add x)
  rw [one_smul] at hh
  exact (hf.differentiable (by simp) (stepCoord i t x)).hasFDerivAt.comp_hasDerivAt t hh

theorem GridBound.difference {i : ι} (h : GridBound a (partialAt i f) M)
    (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    GridBound a (fun x => f (stepCoord i r x) - f x) (|r| * M) := by
  simpa only [stepCoord_zero] using grid_diff_path a (fun u x => f (stepCoord i u x))
    (fun u x => partialAt i f (stepCoord i u x)) r (fun t x => stepCoord_deriv hf i x t)
    (fun t _ => h.shift (t • Pi.single i (1:ℝ)))

theorem GridBound.taylor {i : ι} (h : GridBound a (partialAt i (partialAt i f)) M)
    (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    GridBound a (fun x => f (stepCoord i r x) - f x - r * partialAt i f x) (r^2*M) := by
  let F := fun u x => f (stepCoord i u x) - f x - u * partialAt i f x
  let D := fun u x => partialAt i f (stepCoord i u x) - partialAt i f x
  have hd (t : ℝ) (x : ι → ℝ) : HasDerivAt (fun u => F u x) (D t x) t := by
    have hh := (((stepCoord_deriv hf i x t).sub_const (f x)).sub
      ((hasDerivAt_id' t).mul_const (partialAt i f x)))
    rw [one_mul] at hh
    exact hh
  have hb (t : ℝ) (ht : t ∈ Set.uIcc 0 r) : GridBound a (D t) (|r| * M) := by
    refine (h.difference (partialAt_smooth hf i) t).mono
      (mul_le_mul_of_nonneg_right ?_ h.nonneg)
    rcases Set.mem_uIcc.mp ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [abs_of_nonneg h₁,abs_of_nonneg (h₁.trans h₂)]
      exact h₂
    · rw [abs_of_nonpos h₂,abs_of_nonpos (h₁.trans h₂)]
      exact neg_le_neg h₁
  have h₀ : ∀ x, F 0 x = 0 := by simp [F]
  simpa only [h₀,sub_zero,← mul_assoc,← sq,sq_abs] using grid_diff_path a F D r hd hb

end Hubbard.Line.Cubic
