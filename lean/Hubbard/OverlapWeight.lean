module

public import Hubbard.KMSStrip
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-!
# A weighted bound on the imaginary segment of a KMS strip

An entire Gaussian suppresses the real-time tails on both boundaries.
Its modulus is at least one on the imaginary segment.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Overlap

def weight (a : ℝ) (z : ℂ) : ℂ := Complex.exp (-((a:ℂ)*z)^2)

theorem weight_norm (a : ℝ) (z : ℂ) :
    ‖weight a z‖ = Real.exp ((a*z.im)^2 - (a*z.re)^2) := by
  rw [weight,Complex.norm_exp]
  congr 1
  simp only [sq,Complex.neg_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem strip_weight {β : ℝ} {f : ℂ → ℂ} {lo hi : ℝ → ℂ}
    (hs : KMSStrip β lo hi f) (a : ℝ) :
    KMSStrip β (fun t => weight a t * lo t)
      (fun t => weight a (t + β * Complex.I) * hi t) (fun z => weight a z * f z) := by
  have hw : Differentiable ℂ (weight a) := by unfold weight; fun_prop
  refine ⟨hw.continuous.continuousOn.mul hs.continuous,hw.differentiableOn.mul hs.holomorphic,
    ?_,fun t => by rw [hs.lower],fun t => by rw [hs.upper]⟩
  obtain ⟨B,hB⟩ := hs.bounded
  refine ⟨Real.exp ((a*β)^2) * B,fun z hz => ?_⟩
  rw [norm_mul,weight_norm]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hB z hz) (norm_nonneg _) (Real.exp_pos _).le
  rw [mul_pow a z.im,mul_pow a β]
  exact (sub_le_self _ (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hz.1 hz.2 2) (sq_nonneg _))

theorem strip_bound {β : ℝ} {f : ℂ → ℂ} {lo hi : ℝ → ℂ}
    (hs : KMSStrip β lo hi f) (hb : 0 < β) (a : ℝ) {M : ℝ}
    (he : ∀ t, ‖hi t‖ = ‖lo t‖)
    (hm : ∀ t, Real.exp (-(a*t)^2) * ‖lo t‖ ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc 0 β) :
    ‖f (u * Complex.I)‖ ≤ Real.exp ((a*β)^2) * M := by
  have hw : 1 ≤ ‖weight a (u * Complex.I)‖ := by
    rw [weight_norm,Real.one_le_exp_iff]
    simp [sq_nonneg]
  refine (le_mul_of_one_le_left (norm_nonneg _) hw).trans ?_
  rw [← norm_mul]
  refine (strip_weight hs a).norm_le hb ?_ ?_ _ (by simpa [closedStrip] using hu)
  · intro t
    rw [norm_mul,weight_norm,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
      zero_pow (by decide : 2 ≠ 0),zero_sub]
    exact (hm t).trans (le_mul_of_one_le_left
      ((mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hm t))
      (Real.one_le_exp_iff.mpr (sq_nonneg _)))
  · intro t
    rw [norm_mul,weight_norm,he]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_im,
      Complex.ofReal_re,neg_zero,add_zero,zero_add,sub_eq_add_neg,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm t) (Real.exp_pos _).le

end Hubbard.Line.Overlap
