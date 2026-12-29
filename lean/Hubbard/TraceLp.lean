module

public import Hubbard.TraceCurve

/-! # Norm estimates on the Brownian probability space -/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Hubbard.TraceLp
open TraceBrownian

variable {E : Type*} [NormedAddCommGroup E] {F : Type*} [NormedAddCommGroup F]
  {p q s : ℝ≥0∞} {u v : Ω → E} {w : Ω → F} {x y : Ω → ℝ} {a b : ℝ}

theorem lower (h : MemLp u p prob) (hp : q ≤ p) :
    lpNorm u q prob ≤ lpNorm u p prob :=
  ENNReal.toReal_mono h.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp)

theorem mono (hm : AEStronglyMeasurable u prob) (hx : MemLp x p prob)
    (h : ∀ᵐ ω ∂prob, ‖u ω‖ ≤ x ω) :
    lpNorm u p prob ≤ lpNorm x p prob :=
  ENNReal.toReal_mono hx.eLpNorm_ne_top (eLpNorm_mono_ae_real hm h)

theorem congr (p : ℝ≥0∞) (h : u =ᵐ[prob] v) :
    lpNorm u p prob = lpNorm v p prob :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

theorem sub_rev (p : ℝ≥0∞) (u v : Ω → E) :
    lpNorm (u-v) p prob = lpNorm (v-u) p prob := by
  rw [← neg_sub v u, lpNorm_neg]

theorem triangle (hp : 1 ≤ p) (hu : MemLp u p prob) (hv : MemLp v p prob) (t : Ω → E) :
    lpNorm (u-t) p prob ≤ lpNorm (u-v) p prob + lpNorm (v-t) p prob := by
  simpa only [sub_add_sub_cancel] using lpNorm_add_le (hu.sub hv) (g := v-t) hp

theorem holder (hx : MemLp x p prob) (hy : MemLp y q prob)
    [h : ENNReal.HolderTriple p q s] :
    lpNorm (x*y) s prob ≤ lpNorm x p prob * lpNorm y q prob := by
  rw [← toReal_eLpNorm,← toReal_eLpNorm,← toReal_eLpNorm,← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hx.eLpNorm_ne_top hy.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hx.aestronglyMeasurable hy.aestronglyMeasurable)

theorem eight : ENNReal.HolderTriple 8 8 4 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem four : ENNReal.HolderTriple 4 4 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem two : ENNReal.HolderTriple 2 2 1 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

theorem cauchy (hx : MemLp x 2 prob) (hy : MemLp y 2 prob) :
    |∫ ω, x ω * y ω ∂prob| ≤ lpNorm x 2 prob * lpNorm y 2 prob := by
  let _ := two
  have h := holder hx hy (s := 1)
  rw [lpNorm_one_eq_integral_norm (hx.mul hy (r := 1)).aestronglyMeasurable] at h
  exact (norm_integral_le_integral_norm (fun ω => x ω * y ω)).trans h

end Hubbard.TraceLp
