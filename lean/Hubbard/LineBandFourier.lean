module

public import Hubbard.LineBandProduct

/-!
# Fourier inversion for two absolutely summable lattice correlations

The product of two character series is expanded on the double lattice.
Absolute summability justifies exchanging the integral with this series.
Orthogonality retains precisely the shifted diagonal.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real
namespace Hubbard.Line

variable {a b : ℤ → ℂ} {p : Model} {A B : ChainAlg}

theorem bandIntegral_tsum_phase {ι : Type*} [Countable ι] {u : ι → ℂ}
    (hu : Summable u) (d : ι → ℤ) :
    bandIntegral (fun k => ∑' i, u i * phase k (d i)) =
      ∑' i, if d i = 0 then u i else 0 := by
  let F (i : ι) (k : ℝ) := u i * phase k (d i)
  have hF : ∀ i, IntegrableOn (F i) (Set.Ioc (-π) π) :=
    fun i => ((continuous_phase (d i)).const_mul (u i)).integrableOn_Ioc
  have hs : Summable (fun i => ∫ k in Set.Ioc (-π) π, ‖F i k‖) := by
    simpa only [F,norm_mul,norm_phase,mul_one,setIntegral_const,smul_eq_mul] using
      hu.norm.mul_left (volume.real (Set.Ioc (-π) π))
  change bandIntegral (fun k => ∑' i, F i k) = _
  rw [bandIntegral,← integral_tsum_of_summable_integral_norm hF hs,div_eq_mul_inv,← tsum_mul_right]
  refine tsum_congr fun i => ?_
  rw [← div_eq_mul_inv]
  change bandIntegral (fun k => u i * phase k (d i)) = _
  rw [bandIntegral_mul_left,bandIntegral_phase,mul_ite,mul_one,mul_zero]

theorem summable_joint_coeff (ha : Summable a) (hb : Summable b) :
    Summable (fun q : ℤ × ℤ => a q.1 * b q.2) :=
  Summable.of_norm_bounded (ha.norm.mul_of_nonneg hb.norm (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)) (fun _ => (norm_mul _ _).le)

theorem summable_shifted_coeff (ha : Summable a) (hb : Summable b) (r s : ℤ) :
    Summable (fun z => a z * b (z+s-r)) :=
  (summable_joint_coeff ha hb).comp_injective (i := fun z => (z,z+s-r))
    (fun _ _ h => congrArg Prod.fst h)

theorem band_convolution (ha : Summable a) (hb : Summable b) (r s : ℤ) :
    bandIntegral (fun k => phase k (s-r) * (∑' z, phase k z * a z) *
      (∑' w, phase (-k) w * b w)) =
      ∑' z, a z * b (z+s-r) := by
  let d (q : ℤ × ℤ) := q.1+s-r-q.2
  have he (k : ℝ) : phase k (s-r) * (∑' z, phase k z * a z) * (∑' w, phase (-k) w * b w) =
      ∑' q : ℤ × ℤ, (a q.1 * b q.2) * phase k (d q) := by
    rw [mul_assoc,(summable_phase_mul k ha).tsum_mul_tsum (summable_phase_mul (-k) hb)
      (summable_joint_coeff (summable_phase_mul k ha) (summable_phase_mul (-k) hb)),← tsum_mul_left]
    refine tsum_congr fun q => ?_
    rw [show d q = s-r + q.1 + (-q.2) by unfold d; omega,phase_neg_momentum,phase_add,phase_add]
    ring
  simp_rw [he]
  rw [bandIntegral_tsum_phase (summable_joint_coeff ha hb)]
  have hs : Summable (fun q : ℤ × ℤ => if d q = 0 then a q.1*b q.2 else 0) := by
    refine Summable.of_norm_bounded (summable_joint_coeff ha hb).norm fun q => ?_
    split
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  rw [hs.tsum_prod]
  refine tsum_congr fun z => ?_
  rw [tsum_eq_single (z+s-r)]
  · simp [d]
  · intro w hw
    exact ite_eq_right (by unfold d; dsimp; omega)

theorem continuous_momentumPair (ha : Summable (pairAt p A B)) :
    Continuous (fun k => momentumPair p k A B) := by
  exact continuous_tsum (fun z => (continuous_phase z).mul_const (pairAt p A B z))
    ha.norm (by intro z k; rw [norm_mul,norm_phase,one_mul])

theorem continuous_momentumNorm (ha : Summable (pairAt p A A)) :
    Continuous (fun k => momentumNorm p k A) :=
  (Complex.continuous_re.comp (continuous_momentumPair ha)).sqrt

theorem bandIntegral_polynomial (D : Finset ℤ) (v : ℤ → ℂ) {f : ℝ → ℂ}
    (hf : Continuous f) :
    bandIntegral (fun k => (‖bandPolynomial D v k‖:ℂ)^2 * f k) =
      ∑ r ∈ D, ∑ s ∈ D, star (v r) * v s *
        bandIntegral (fun k => phase k (s-r) * f k) := by
  let g (r s : ℤ) (k : ℝ) := star (v r) * v s * (phase k (s-r) * f k)
  have he (k : ℝ) : (‖bandPolynomial D v k‖:ℂ)^2 * f k =
      ∑ r ∈ D, ∑ s ∈ D, g r s k := by
    rw [← Complex.conj_mul',bandPolynomial,map_sum,Finset.sum_mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold g
    rw [map_mul,sub_eq_add_neg,phase_add,phase_neg,Complex.star_def]
    ring
  have hg (r s : ℤ) : Continuous (g r s) :=
    ((continuous_phase (s-r)).mul hf).const_mul _
  simp_rw [he]
  rw [bandIntegral_sum D (f := fun r k => ∑ s ∈ D, g r s k)
    (fun r _ => continuous_finsetSum D (fun s _ => hg r s))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [bandIntegral_sum D (f := g r) (fun s _ => hg r s)]
  exact Finset.sum_congr rfl fun s _ => bandIntegral_mul_left _ _

theorem band_parseval (D : Finset ℤ) (v : ℤ → ℂ) :
    bandRealIntegral (fun k => ‖bandPolynomial D v k‖ ^ 2) = ∑ r ∈ D, ‖v r‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← bandIntegral_real]
  have h := bandIntegral_polynomial D v (f := fun _ => 1) continuous_const
  simp only [mul_one,bandIntegral_phase,sub_eq_zero,mul_ite,mul_zero,
    Finset.sum_ite_eq'] at h
  simp only [Complex.ofReal_pow,Complex.ofReal_sum]
  rw [h]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [hr,ite_true,Complex.star_def,Complex.conj_mul']

/-- The factorized contribution to the square of the norm. -/
theorem band_convolution_integral (D : Finset ℤ) (v : ℤ → ℂ)
    (ha : Summable (pairAt p A A)) (hb : Summable (pairAt p B B)) :
    (bandRealIntegral (fun k => ‖bandPolynomial D v k‖^2 * momentumNorm p k A ^ 2 *
      momentumNorm p (-k) B ^ 2) : ℂ) =
      ∑ r ∈ D, ∑ s ∈ D, star (v r) * v s *
        (∑' z, pairAt p A A z * pairAt p B B (z+s-r)) := by
  have hc : Continuous (fun k => momentumPair p k A A * momentumPair p (-k) B B) :=
    (continuous_momentumPair ha).mul ((continuous_momentumPair hb).comp continuous_neg)
  have he (k : ℝ) : ((‖bandPolynomial D v k‖^2 * momentumNorm p k A ^ 2 *
      momentumNorm p (-k) B ^ 2 : ℝ) : ℂ) =
      (‖bandPolynomial D v k‖:ℂ)^2 * (momentumPair p k A A * momentumPair p (-k) B B) := by
    rw [momentumPair_eq_sq ha, momentumPair_eq_sq hb]
    push_cast
    ring
  rw [← bandIntegral_real]
  simp_rw [he]
  rw [bandIntegral_polynomial D v hc]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← band_convolution ha hb r s]
  simp only [momentumPair,mul_assoc]

end Hubbard.Line