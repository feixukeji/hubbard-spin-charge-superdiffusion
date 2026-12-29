module

public import Hubbard.LineBandParseval

/-!
# Factorization of the squared momentum norm

The four-point remainder is summed absolutely before applying Fourier inversion.
The bound uses the squared ℓ¹ mass of the finite weight, with no factor from
summing translations.
-/

@[expose] public section
noncomputable section
open Real
namespace Hubbard.Line

variable {p : Model} {A B : ChainAlg} {D : Finset ℤ} {v : ℤ → ℂ} {E : ℝ}

theorem pairAt_bandProduct (p : Model) (D : Finset ℤ) (v : ℤ → ℂ)
    (A B : ChainAlg) (z : ℤ) :
    pairAt p (bandProduct D v A B) (bandProduct D v A B) z =
      ∑ r ∈ D, ∑ s ∈ D, star (v r) * v s *
        pairAt p (A * translate r B) (A * translate s B) z := by
  rw [pairAt, bandProduct, map_sum, chainCov_finset_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [star_smul,map_smul,chainCov_smul_smul]
  rfl

theorem hasSum_bandProduct
    (h : ∀ r ∈ D, ∀ s ∈ D, Summable (pairAt p (A * translate r B) (A * translate s B)))
    (v : ℤ → ℂ) :
    HasSum (pairAt p (bandProduct D v A B) (bandProduct D v A B))
      (∑ r ∈ D, ∑ s ∈ D, star (v r) * v s *
        (∑' z, pairAt p (A * translate r B) (A * translate s B) z)) := by
  rw [show pairAt p (bandProduct D v A B) (bandProduct D v A B) = _ from
    funext (pairAt_bandProduct p D v A B)]
  exact hasSum_sum fun r hr => hasSum_sum fun s hs =>
    (h r hr s hs).hasSum.mul_left _

theorem band_factor (v : ℤ → ℂ)
    (ha : Summable (pairAt p A A)) (hb : Summable (pairAt p B B))
    (h : ∀ r ∈ D, ∀ s ∈ D,
      let f := fun z => pairAt p (A * translate r B) (A * translate s B) z -
        pairAt p A A z * pairAt p B B (z+s-r)
      Summable f ∧ (∑' z, ‖f z‖) ≤ E) :
    |momentumNorm p 0 (bandProduct D v A B)^2 -
      bandRealIntegral (fun k => ‖bandPolynomial D v k‖^2 * momentumNorm p k A ^ 2 *
        momentumNorm p (-k) B ^ 2)| ≤ (∑ i ∈ D, ‖v i‖)^2 * E := by
  have hs (r) (hr : r ∈ D) (s) (hs : s ∈ D) :
      Summable (pairAt p (A * translate r B) (A * translate s B)) := by
    refine ((h r hr s hs).1.add (summable_shifted_coeff ha hb r s)).congr fun z => ?_
    exact sub_add_cancel _ _
  have ht := hasSum_bandProduct hs v
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub,
    ← momentumPair_eq_sq ht.summable, band_convolution_integral D v ha hb, momentumPair]
  simp only [phase_zero_left,one_mul]
  rw [ht.tsum_eq, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr => ?_)
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hS => ?_)
  rw [← mul_sub, ← (hs r hr s hS).tsum_sub (summable_shifted_coeff ha hb r s),
    norm_mul,norm_mul,norm_star]
  exact mul_le_mul_of_nonneg_left
    ((norm_tsum_le_tsum_norm (h r hr s hS).1.norm).trans (h r hr s hS).2) (by positivity)

end Hubbard.Line