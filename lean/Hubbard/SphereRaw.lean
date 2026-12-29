module

public import Hubbard.SphereRawQuadratic

/-!
# Increments of squared length and the Bloch numerators

At `r(1+i)` the drift is multiplication by a purely imaginary scalar.
It has zero first variation on both observables. The three quadratic
noise terms give the drifts `3*r²/2` and `-r²/2` respectively.
-/

@[expose] public section
noncomputable section
open MeasureTheory Finset
namespace Hubbard.Sphere
open TraceBrownian TraceSystem TraceNodes

namespace Raw

private theorem sqLen_smul (x : Row) (z : ℂ) :
    sqLen (z • x) = ‖z‖^2 * sqLen x := by
  simp only [sqLen,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,mul_add]

private theorem blochNum_smul (x : Row) (k : Fin 3) (z : ℂ) :
    blochNum (z • x) k = ‖z‖^2 * blochNum x k := by
  have he : (z • x) 0 * star ((z • x) 1) =
      ((‖z‖^2 : ℝ) : ℂ) * (x 0 * star (x 1)) := by
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,star_mul,
      Complex.sq_norm,← Complex.mul_conj,Complex.star_def]
    ring
  fin_cases k
  · change 2 * ((z • x) 0 * star ((z • x) 1)).re = ‖z‖^2 * (2 * (x 0 * star (x 1)).re)
    rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring
  · change 2 * ((z • x) 0 * star ((z • x) 1)).im = ‖z‖^2 * (2 * (x 0 * star (x 1)).im)
    rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  · simp [blochNum,mul_pow,mul_sub]

theorem spectralD_target (r : ℝ) :
    spectralD (target r) 0 =
      ((-3/4:ℂ) * (r:ℂ)^2 * Complex.I) • (1 : AuxSplit.Mat ℂ) := by
  rw [spectralD,driftBlock,Complex.ofReal_zero,zero_smul,add_zero,
    Line.RingLocalGenerator.squares,Line.Insertion.sum_axes]
  simp only [Line.RingLocalGenerator.basis_square,← add_smul,smul_smul]
  congr 1
  rw [target]
  ring_nf
  simp [Complex.I_sq]

private theorem first_drift_zero (r : ℝ) (x : Row) (f : Row → ℝ)
    (hf : ∀ z : ℂ, f (z • x) = ‖z‖^2 * f x) :
    first x (Matrix.vecMul x (spectralD (target r) 0)) f = 0 := by
  let c := (-3/4:ℂ) * (r:ℂ)^2 * Complex.I
  have hc : star c = -c := by simp [c]
  have hn : ‖1+c‖ = ‖1-c‖ := by
    rw [← norm_star,star_add,star_one,hc,sub_eq_add_neg]
  rw [first_apply,spectralD_target,Matrix.vecMul_smul,Matrix.vecMul_one]
  change (f (x + c • x) - f (x - c • x)) / 2 = 0
  rw [show x + c • x = (1+c) • x by rw [add_smul,one_smul],
    show x - c • x = (1-c) • x by rw [sub_smul,one_smul],hf,hf,hn,sub_self,zero_div]

theorem spectralV_target (r : ℝ) (j : Fin 3) :
    spectralV (target r) j = r • spectralV (target 1) j := by
  rw [spectralV,spectralV,← Complex.coe_smul,smul_smul,target,target,Complex.ofReal_one,one_mul]

private theorem plus_noise (r : ℝ) (x : Row) (j : Fin 3) :
    x + Matrix.vecMul x (spectralV (target r) j) = kick x j r := by
  rw [spectralV_target,Matrix.vecMul_smul,kick]

private theorem minus_noise (r : ℝ) (x : Row) (j : Fin 3) :
    x - Matrix.vecMul x (spectralV (target r) j) = kick x j (-r) := by
  rw [spectralV_target,Matrix.vecMul_smul,kick,neg_smul,sub_eq_add_neg]

theorem first_length (r : ℝ) (x : Row) (j : Fin 3) :
    first x (Matrix.vecMul x (spectralV (target r) j)) sqLen = r * blochNum x j := by
  rw [first_apply,plus_noise,minus_noise,RowCalc.length_poly,RowCalc.length_poly]
  ring

theorem drift_length (r : ℝ) (x : Row) :
    drift (spectralD (target r) 0) (spectralV (target r)) x sqLen = 3/2*r^2*sqLen x := by
  have hs (j : Fin 3) : second x (Matrix.vecMul x (spectralV (target r) j)) sqLen =
      r^2/2 * sqLen x := by
    rw [second_apply,plus_noise,minus_noise,RowCalc.length_poly,RowCalc.length_poly]
    ring
  rw [drift_apply,first_drift_zero r x sqLen (sqLen_smul x)]
  simp only [Fin.sum_univ_three,hs]
  ring

theorem first_numerator (r : ℝ) (x : Row) (j k : Fin 3) :
    first x (Matrix.vecMul x (spectralV (target r) j)) (fun v => blochNum v k) =
      r * RowCalc.linear (sqLen x) (blochNum x) j k := by
  rw [first_apply,plus_noise,minus_noise,RowCalc.numerator_poly,RowCalc.numerator_poly]
  ring

theorem drift_numerator (r : ℝ) (x : Row) (k : Fin 3) :
    drift (spectralD (target r) 0) (spectralV (target r)) x (fun v => blochNum v k) =
      -(1/2)*r^2*blochNum x k := by
  have hs (j : Fin 3) :
      second x (Matrix.vecMul x (spectralV (target r) j)) (fun v => blochNum v k) =
        r^2/2 * ((if j = k then 2*blochNum x k else 0) - blochNum x k) := by
    rw [second_apply,plus_noise,minus_noise,RowCalc.numerator_poly,RowCalc.numerator_poly]
    ring
  rw [drift_apply,first_drift_zero r x _ (blochNum_smul x k),zero_add]
  simp_rw [hs]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib]
  simp
  ring

end Raw

variable {J : Type*} (a : J → Size) (u : J → Ω → Row) (r : ℝ)
  (hu : ∀ j : Fin 2, AllMoments prob (fun i ω => u i ω j))
include hu

theorem increment_sqLen :
    Increment a
      (fun i w => sqLen (rowStep a u (spectralD (target r) 0) (spectralV (target r)) i w))
      (fun i ω => sqLen (u i ω))
      (fun i ω => r • blochNum (u i ω))
      (fun i ω => 3/2*r^2*sqLen (u i ω)) := by
  refine Increment.replace (Raw.length_rule a u _ _ hu)
    (fun i => ae_of_all _ fun ω => ?_) (fun i => ae_of_all _ fun ω => Raw.drift_length r (u i ω))
  exact funext fun j => Raw.first_length r (u i ω) j

theorem increment_blochNum (k : Fin 3) :
    Increment a
      (fun i w => blochNum (rowStep a u (spectralD (target r) 0) (spectralV (target r)) i w) k)
      (fun i ω => blochNum (u i ω) k)
      (fun i ω j => r * RowCalc.linear (sqLen (u i ω)) (blochNum (u i ω)) j k)
      (fun i ω => -(1/2)*r^2*blochNum (u i ω) k) := by
  refine Increment.replace (Raw.numerator_rule a u _ _ hu k)
    (fun i => ae_of_all _ fun ω => ?_) (fun i => ae_of_all _ fun ω => Raw.drift_numerator r (u i ω) k)
  exact funext fun j => Raw.first_numerator r (u i ω) j k

end Hubbard.Sphere
