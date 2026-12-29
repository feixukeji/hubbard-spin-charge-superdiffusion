module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Ordered coordinate derivatives of the cubic coefficients

The first letter is applied first. No identification of derivatives
up to permutation is needed in the estimates.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {f g : (ι → ℝ) → ℝ}

def partialAt (i : ι) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :=
  fderiv ℝ f x (Pi.single i 1)

def jet (w : List ι) (f : (ι → ℝ) → ℝ) :=
  w.foldl (fun g i => partialAt i g) f

omit [Fintype ι] in
@[simp] theorem jet_nil (f : (ι → ℝ) → ℝ) : jet [] f = f := rfl

omit [Fintype ι] in
@[simp] theorem jet_cons (i : ι) (w : List ι) (f : (ι → ℝ) → ℝ) :
    jet (i :: w) f = jet w (partialAt i f) := rfl

omit [Fintype ι] in
theorem jet_append (v w : List ι) (f : (ι → ℝ) → ℝ) :
    jet (v ++ w) f = jet w (jet v f) := List.foldl_append

theorem partialAt_smooth (hf : ContDiff ℝ ∞ f) (i : ι) :
    ContDiff ℝ ∞ (partialAt i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem jet_smooth (hf : ContDiff ℝ ∞ f) (w : List ι) :
    ContDiff ℝ ∞ (jet w f) := by
  induction w generalizing f with
  | nil => exact hf
  | cons i w ih => exact ih (partialAt_smooth hf i)

theorem partialAt_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : ι) :
    partialAt i (f+g) = partialAt i f + partialAt i g := by
  funext x
  simp only [partialAt, fderiv_add (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), add_apply, Pi.add_apply]

theorem partialAt_smul (hf : ContDiff ℝ ∞ f) (i : ι) (c : ℝ) :
    partialAt i (c • f) = c • partialAt i f := by
  funext x
  change fderiv ℝ (fun y => c * f y) x _ = c * fderiv ℝ f x _
  rw [fderiv_const_mul (hf.differentiable (by simp) x)]
  rfl

theorem partialAt_mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : ι) :
    partialAt i (f*g) = partialAt i f * g + f * partialAt i g := by
  funext x
  simp only [partialAt, fderiv_mul (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), add_apply,
    smul_apply, smul_eq_mul, Pi.add_apply, Pi.mul_apply]
  rw [add_comm, mul_comm (g x)]

theorem jet_add (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : List ι) :
    jet w (f+g) = jet w f + jet w g := by
  induction w generalizing f g with
  | nil => rfl
  | cons i w ih =>
    rw [jet_cons, partialAt_add hf hg, ih (partialAt_smooth hf i) (partialAt_smooth hg i)]
    rfl

theorem jet_smul (hf : ContDiff ℝ ∞ f) (w : List ι) (c : ℝ) :
    jet w (c • f) = c • jet w f := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    rw [jet_cons, partialAt_smul hf, ih (partialAt_smooth hf i)]
    rfl

omit [Fintype ι] in
@[simp] theorem partialAt_const (i : ι) (c : ℝ) :
    partialAt i (fun _ => c) = 0 := by
  ext x
  simp [partialAt]

omit [Fintype ι] in
theorem jet_const (w : List ι) (c : ℝ) (hw : w ≠ []) :
    jet w (fun _ => c) = 0 := by
  cases w with
  | nil => contradiction
  | cons i w =>
    rw [jet_cons, partialAt_const]
    clear hw
    induction w with
    | nil => rfl
    | cons j w ih =>
      rw [jet_cons, show partialAt j (0 : (ι → ℝ) → ℝ) = 0 from partialAt_const j 0]
      exact ih

end Hubbard.Line.Cubic
