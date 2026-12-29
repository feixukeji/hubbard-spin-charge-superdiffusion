module

public import Hubbard.CubicJetGevrey
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Coordinate differences and the Gevrey estimates for the cubic cutoff
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem partialAt_comp_linear {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (L : (ι → ℝ) →L[ℝ] ℝ) (i : ι) :
    partialAt i (f ∘ L) = L (Pi.single i 1) • (deriv f ∘ L) := by
  funext x
  have hd := (hf.differentiable (by simp) (L x)).hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt
  rw [partialAt,hd.fderiv]
  exact mul_comm (deriv f (L x)) _

theorem jet_comp_linear_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (L : (ι → ℝ) →L[ℝ] ℝ) {r : ℝ} (hr : 0 ≤ r) (hL : ∀ b, |L (Pi.single b 1)| ≤ r)
    (w : List ι) (x : ι → ℝ) :
    |jet w (f ∘ L) x| ≤ r^w.length * |iteratedDeriv w.length f (L x)| := by
  induction w generalizing f with
  | nil => simp
  | cons i w ih =>
    have hd := (contDiff_infty_iff_deriv.mp hf).2
    rw [jet_cons, partialAt_comp_linear hf L i, jet_smul (hd.comp L.contDiff),
      Pi.smul_apply,smul_eq_mul,abs_mul,List.length_cons,iteratedDeriv_succ',pow_succ']
    exact (mul_le_mul (hL i) (ih hd) (abs_nonneg _) hr).trans_eq (mul_assoc _ _ _).symm

def pairLinear (ℓ : ℝ) (i j : Fin 3) : Triple →L[ℝ] ℝ :=
  ℓ⁻¹ • ((ContinuousLinearMap.proj j : Triple →L[ℝ] ℝ) -
    (ContinuousLinearMap.proj i : Triple →L[ℝ] ℝ))

theorem pairLinear_apply (ℓ : ℝ) (i j : Fin 3) (x : Triple) :
    pairLinear ℓ i j x = (x j - x i)/ℓ := by
  rw [div_eq_inv_mul]
  rfl

theorem pairLinear_le {ℓ : ℝ} (hℓ : 0 < ℓ) (i j b : Fin 3) :
    |pairLinear ℓ i j (Pi.single b 1)| ≤ ℓ⁻¹ := by
  rw [pairLinear_apply,abs_div,abs_of_pos hℓ,← one_div,div_le_div_iff_of_pos_right hℓ]
  simp only [Pi.single_apply]
  split_ifs <;> norm_num

variable {ℓ C : ℝ}

theorem coordCut_jetBound (hℓ : 0 < ℓ) (hC : 1 ≤ C)
    (h : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n gevreyCutoff x| ≤
      C^(n+1) * (n.factorial : ℝ)^2) (i j : Fin 3) :
    JetBound (coordCut ℓ i j) C (C*ℓ⁻¹) := by
  have hc : 0 ≤ C := by linarith
  refine ⟨hc,by positivity,coordCut_smooth ℓ i j,fun w x => ?_⟩
  have e : coordCut ℓ i j = gevreyCutoff ∘ pairLinear ℓ i j := by
    funext y
    rw [coordCut,Function.comp_apply,pairLinear_apply]
  rw [e]
  refine (jet_comp_linear_le gevreyCutoff_smooth (pairLinear ℓ i j) (r := ℓ⁻¹) (by positivity)
    (pairLinear_le hℓ i j) w x).trans ?_
  refine (mul_le_mul_of_nonneg_left (h w.length _) (by positivity)).trans_eq ?_
  rw [pow_succ,mul_pow]
  ring

theorem leadingFactor_eq (ℓ : ℝ) (x : Triple) :
    leadingFactor true ℓ x =
      -ℓ⁻¹ * ((deriv gevreyCutoff ((x 1-x 0)/ℓ) * gevreyCutoff ((x 2-x 0)/ℓ) +
        gevreyCutoff ((x 1-x 0)/ℓ) * deriv gevreyCutoff ((x 2-x 0)/ℓ)) *
          gevreyCutoff ((x 2-x 1)/ℓ)) := by
  have h (i j : Fin 3) : partialAt 0 (coordCut ℓ i j) x =
        (((Pi.single (0:Fin 3) 1 : Triple) j - (Pi.single (0:Fin 3) 1 : Triple) i)/ℓ) *
        deriv gevreyCutoff ((x j - x i)/ℓ) := by
    have e : coordCut ℓ i j = gevreyCutoff ∘ pairLinear ℓ i j := by
      funext y
      rw [coordCut,Function.comp_apply,pairLinear_apply]
    rw [e,partialAt_comp_linear gevreyCutoff_smooth,Pi.smul_apply,smul_eq_mul,
      Function.comp_apply,pairLinear_apply,pairLinear_apply]
  change partialAt 0 (phiTriple ℓ) x = _
  rw [phiTriple,partialAt_mul (f := coordCut ℓ 0 1 * coordCut ℓ 0 2)
      ((coordCut_smooth ℓ 0 1).mul (coordCut_smooth ℓ 0 2))
      (coordCut_smooth ℓ 1 2),partialAt_mul (coordCut_smooth ℓ 0 1) (coordCut_smooth ℓ 0 2)]
  simp only [Pi.mul_apply,Pi.add_apply,h]
  norm_num [Pi.single_apply,coordCut,div_eq_mul_inv]
  <;> ring

end Hubbard.Line.Cubic
