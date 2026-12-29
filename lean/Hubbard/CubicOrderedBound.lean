module

public import Hubbard.CubicJetLinear

/-!
# Uniform mixed derivative bounds for the ordered cubic replacement

The leading derivative is taken at the outer scale before the collision
layer is inserted. This leaves a factor of the reciprocal outer scale
even on arbitrarily fine layers.
-/

@[expose] public section
noncomputable section
open scoped ContDiff
namespace Hubbard.Line.Cubic

section
variable {C ℓ : ℝ} (hC : 1 ≤ C)
  (h : ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n gevreyCutoff x| ≤
      C^(n+1) * (n.factorial : ℝ)^2)
include hC h

theorem phiTriple_jetBound (hℓ : 0 < ℓ) :
    JetBound (phiTriple ℓ) (C^3) (4*(C*ℓ⁻¹)) :=
  (coordCut_jetBound hℓ hC h 0 1).mul3 (coordCut_jetBound hℓ hC h 0 2)
    (coordCut_jetBound hℓ hC h 1 2)

theorem zeta_jetBound (hℓ : 0 < ℓ) :
    JetBound (fun x : Triple => zeta gevreyCutoff ℓ (x 0) (x 1) (x 2))
      ((1+C)^3) (4*(C*ℓ⁻¹)) := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hc' (i j : Fin 3) : JetBound (1 - coordCut ℓ i j) (1+C) (C*ℓ⁻¹) :=
    (JetBound.one (Fin 3) (by positivity)).sub (coordCut_jetBound hℓ hC h i j)
  exact (hc' 0 1).mul3 (hc' 0 2) (hc' 1 2)

theorem layerTriple_jetBound (hℓ : 0 < ℓ) (n : ℕ) :
    JetBound (layerTriple ℓ n) ((1+C)^3+(1+C)^3) (16*(C*(dyadic ℓ n)⁻¹)) := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hd := dyadic_pos hℓ n
  have hh : (2*dyadic ℓ n)⁻¹ ≤ (dyadic ℓ n)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hd
      (show dyadic ℓ n ≤ 2*dyadic ℓ n by linarith)
  have he : 4*(C*(2*dyadic ℓ n)⁻¹) ≤ 4*(C*(dyadic ℓ n)⁻¹) := by gcongr
  exact ((zeta_jetBound hC h hd).sub ((zeta_jetBound hC h (by positivity : 0 < 2*dyadic ℓ n)).mono
    le_rfl he)).mono le_rfl (by gcongr; norm_num)

theorem leadingFactor_jetBound (lead : Bool) (hℓ : 0 < ℓ) (n : ℕ) :
    JetBound (leadingFactor lead ℓ)
      ((if lead then ℓ⁻¹ else 1)*(C^3+C^3*(4*C))) (16*(C*(dyadic ℓ n)⁻¹)) := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hr : ℓ⁻¹ ≤ (dyadic ℓ n)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (dyadic_pos hℓ n) (dyadic_le hℓ.le n)
  have hp := phiTriple_jetBound hC h hℓ
  cases lead
  · simp only [leadingFactor,Bool.false_eq_true,↓reduceIte,one_mul]
    refine hp.mono (le_add_of_nonneg_right (by positivity)) ?_
    gcongr <;> norm_num
  · simp only [leadingFactor,↓reduceIte]
    refine (hp.partialAt_bound 0).mono ?_ ?_
    · rw [mul_add,show C^3*(4*(C*ℓ⁻¹)) = ℓ⁻¹*(C^3*(4*C)) by ring]
      exact le_add_of_nonneg_left (by positivity)
    · rw [← mul_assoc (4:ℝ) 4,show (4:ℝ)*4 = 16 by norm_num]
      gcongr

theorem fullKernel_jetBound (lead : Bool) (hℓ : 0 < ℓ) (n : ℕ) :
    JetBound (fullKernel lead ℓ n)
      ((if lead then ℓ⁻¹ else 1) * ((C^3+C^3*(4*C))*((1+C)^3+(1+C)^3)))
      ((32*C)*(dyadic ℓ n)⁻¹) := by
  rw [← mul_assoc (if lead then ℓ⁻¹ else 1),show 32*C*(dyadic ℓ n)⁻¹ =
    2*(16*(C*(dyadic ℓ n)⁻¹)) by ring]
  exact (leadingFactor_jetBound hC h lead hℓ n).mul (layerTriple_jetBound hC h hℓ n)

end

theorem orderedKernel_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (lead : Bool) (σ : TripleOrder) (ℓ : ℝ) (n : ℕ)
      (w : List (Fin 3)) (x : Triple), 0 < ℓ →
      |jet w (orderedKernel lead σ ℓ n) x| ≤
        (if lead then ℓ⁻¹ else 1) * C^(w.length+1) *
          (w.length.factorial : ℝ)^2 * (dyadic ℓ n)⁻¹ ^ w.length := by
  obtain ⟨C,hC,h⟩ := gevreyCutoff_bound
  let A := (C^3+C^3*(4*C))*((1+C)^3+(1+C)^3)
  let K := max (32*C) A
  have hk : 32*C ≤ K := le_max_left _ _
  have hk' : 1 ≤ K := by linarith
  refine ⟨K,hk',fun lead σ ℓ n w x hℓ => ?_⟩
  have ha : 0 ≤ (if lead then ℓ⁻¹ else 1) := by split <;> positivity
  have hd := dyadic_pos hℓ n
  have hb : JetBound (fullKernel lead ℓ n) ((if lead then ℓ⁻¹ else 1)*K)
      (K*(dyadic ℓ n)⁻¹) :=
    (fullKernel_jetBound hC h lead hℓ n).mono
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
      (mul_le_mul_of_nonneg_right hk (by positivity))
  rcases orderedKernel_germ lead σ hℓ n x with he | he
  · rw [(jet_congr_nhds w he).self_of_nhds]
    refine (hb.bound w x).trans_eq ?_
    rw [pow_succ,mul_pow]
    ring
  · rw [jet_zero_germ w he,abs_zero]
    have : 0 ≤ K := by linarith
    positivity

end Hubbard.Line.Cubic
