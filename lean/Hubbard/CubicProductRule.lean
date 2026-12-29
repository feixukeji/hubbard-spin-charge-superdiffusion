module

public import Hubbard.CubicMass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Product rule at the three new sites and at each old site

Each of the first three derivatives contributes exactly a third of the
derivative at the old current site. Derivatives at old spin sites only
differentiate the old coefficient.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def pull (e : κ → ι) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (e j)

omit [Fintype ι] [Fintype κ] in
theorem pull_apply (e : κ → ι) (x : ι → ℝ) : pull e x = x ∘ e := rfl

def baryMap : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let pr (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  (1/3 : ℝ) • ((pr 0 + pr 1) + pr 2)

theorem baryMap_apply (x : Fin 3 → ℝ) : baryMap x = bary x := by
  change (1/3 : ℝ) * (x 0 + x 1 + x 2) = (x 0 + x 1 + x 2) / 3
  ring

def collapseMap : (Fin 3 ⊕ ι → ℝ) →L[ℝ] (Option ι → ℝ) :=
  ContinuousLinearMap.pi fun i => Option.elim i (baryMap.comp (pull Sum.inl))
    (fun j => ContinuousLinearMap.proj (.inr j))

omit [Fintype ι] in
theorem collapseMap_apply (x : Fin 3 ⊕ ι → ℝ) : collapseMap x = collapse x := by
  funext i
  cases i with
  | none => exact baryMap_apply (firstThree x)
  | some => rfl

theorem insertTriple_smooth {h : (Fin 3 → ℝ) → ℝ} {f : (Option ι → ℝ) → ℝ}
    (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (insertTriple h f) := by
  have he : (collapse : (Fin 3 ⊕ ι → ℝ) → _) = ⇑collapseMap := (funext collapseMap_apply).symm
  unfold insertTriple
  rw [he]
  exact (hh.comp (pull Sum.inl).contDiff).mul (hf.comp collapseMap.contDiff)

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq κ] in
theorem partialAt_linear {f : (κ → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) (i : ι) (x : ι → ℝ) :
    partialAt i (f ∘ L) x = fderiv ℝ f (L x) (L (Pi.single i 1)) := by
  rw [partialAt, ((hf.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv]
  rfl

omit [Fintype ι] [Fintype κ] in
theorem pull_equiv_single (e : ι ≃ κ) (i : κ) :
    pull e (Pi.single i 1) = Pi.single (e.symm i) 1 := by
  funext j
  simp [pull_apply,Pi.single_apply,Equiv.eq_symm_apply]

theorem partialAt_rename {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (e : ι ≃ κ) (i : κ) :
    partialAt i (rename e f) = rename e (partialAt (e.symm i) f) := by
  funext x
  exact (partialAt_linear hf (pull e) i x).trans (by rw [pull_equiv_single]; rfl)

theorem jet_rename {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (e : ι ≃ κ) (w : List κ) :
    jet w (rename e f) = rename e (jet (w.map e.symm) f) := by
  induction w generalizing f with
  | nil => rfl
  | cons i w ih => rw [jet_cons,partialAt_rename hf,ih (partialAt_smooth hf _)]; rfl

theorem CoeffBound.rename {f : (ι → ℝ) → ℝ} {a : ι} {σ M : ℝ}
    (h : CoeffBound a σ f M) (e : ι ≃ κ) : CoeffBound (e a) σ (Cubic.rename e f) M := by
  obtain ⟨A,hA,hg⟩ := h.majorant
  refine ⟨h.smooth.comp (pull e).contDiff,h.stationary.rename e,_,hA.rename e,fun w => ?_⟩
  rw [jet_rename h.smooth]
  exact (hg _).rename e

variable {h : (Fin 3 → ℝ) → ℝ} {f : (Option ι → ℝ) → ℝ}

omit [Fintype ι] in
theorem collapseMap_inl (i : Fin 3) :
    collapseMap (ι := ι) (Pi.single (.inl i) 1) =
      (1/3:ℝ) • Pi.single none 1 := by
  rw [collapseMap_apply]
  funext j
  cases j with
  | none =>
    fin_cases i <;> norm_num [collapse,firstThree,bary,Pi.single_apply]
  | some => simp [collapse]

omit [Fintype ι] in
theorem collapseMap_inr (i : ι) :
    collapseMap (Pi.single (.inr i) 1) = Pi.single (some i) 1 := by
  rw [collapseMap_apply]
  funext j
  cases j <;> simp [collapse,firstThree,bary,Pi.single_apply]

omit [Fintype ι] in
theorem pull_inl_inl (i : Fin 3) :
    pull (Sum.inl : Fin 3 → Fin 3 ⊕ ι) (Pi.single (.inl i) 1) = Pi.single i 1 := by
  ext j
  simp [pull_apply,Pi.single_apply]

omit [Fintype ι] in
theorem pull_inl_inr (i : ι) :
    pull (Sum.inl : Fin 3 → Fin 3 ⊕ ι) (Pi.single (.inr i) 1) = 0 := by
  ext j
  simp [pull_apply]

omit [DecidableEq ι] [Fintype ι] in
theorem insertTriple_eq (h : (Fin 3 → ℝ) → ℝ) (f : (Option ι → ℝ) → ℝ) :
    insertTriple h f = (h ∘ pull Sum.inl) * (f ∘ collapseMap) := by
  funext x
  change h _ * f _ = h _ * f (collapseMap x)
  rw [collapseMap_apply]
  rfl

theorem partialAt_insert_inl (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    partialAt (.inl i) (insertTriple h f) = insertTriple (partialAt i h) f +
      (1/3:ℝ) • insertTriple h (partialAt none f) := by
  simp only [insertTriple_eq]
  rw [partialAt_mul (hh.comp (pull Sum.inl).contDiff) (hf.comp collapseMap.contDiff)]
  funext x
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply,partialAt_linear hh,partialAt_linear hf,
    collapseMap_inl,pull_inl_inl,map_smul,smul_eq_mul,Function.comp_apply]
  unfold partialAt
  ring

theorem partialAt_insert_inr (hh : ContDiff ℝ ∞ h) (hf : ContDiff ℝ ∞ f) (i : ι) :
    partialAt (.inr i) (insertTriple h f) = insertTriple h (partialAt (some i) f) := by
  simp only [insertTriple_eq]
  rw [partialAt_mul (hh.comp (pull Sum.inl).contDiff) (hf.comp collapseMap.contDiff)]
  funext x
  simp only [Pi.add_apply,Pi.mul_apply,partialAt_linear hh,partialAt_linear hf,
    collapseMap_inr,pull_inl_inr,map_zero,zero_mul,zero_add,Function.comp_apply]
  rfl

end Hubbard.Line.Cubic
