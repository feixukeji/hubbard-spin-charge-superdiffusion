module

public import Hubbard.LineMomentumNorm

/-!
# Bochner integration in momentum seminorms

A uniform localization bound gives a summable estimate for the translated
half-line differences on the entire time interval. It justifies commuting
the Fourier series with the time integral in the centred Gibbs space.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace Hubbard.Line
open GNS

variable (p : Model) (k : ℝ) {a b : ℤ} {T M C : ℝ} {f : ℝ → ChainAlg}

theorem regular_ket_integral (hT : 0 ≤ T) (hf : Continuous f)
    (hm : ∀ t ∈ Set.Icc 0 T, LR.Approx a b M (f t)) :
    Regular p (ket p (∫ t in (0:ℝ)..T, f t)) := by
  have hs := ((LR.hasSum_ratio p (a.natAbs+b.natAbs+1)).mul_right (5*M)).summable
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hs.mul_right |T|)
  intro i
  let L := (F p i).comp (ketL p)
  change ‖L (∫ t in (0:ℝ)..T, f t)‖ ≤ _
  rw [← L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 T)]
  have hi (t : ℝ) (ht : t ∈ Set.uIoc 0 T) : t ∈ Set.Icc 0 T := by
    rw [Set.uIoc_of_le hT] at ht
    exact Set.Ioc_subset_Icc_self ht
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := T) (f := fun t => L (f t))
    (fun t ht => (hm t (hi t ht)).F_bound p i)

theorem fiber_ket_integral (hT : 0 ≤ T) (hf : Continuous f)
    (hm : ∀ t ∈ Set.Icc 0 T, LR.Approx a b M (f t)) :
    fiber p k (ket p (∫ t in (0:ℝ)..T, f t)) =
      ∫ t in (0:ℝ)..T, fiber p k (ket p (f t)) := by
  let D := fun i : ℤ => LR.ratio p ^ (i.natAbs-(a.natAbs+b.natAbs+1)) * (5*M)
  have hs : Summable D := ((LR.hasSum_ratio p _).mul_right _).summable
  let L := fun i => (pieceL p k i).comp (ketL p)
  have hi (t : ℝ) (ht : t ∈ Set.uIoc 0 T) : t ∈ Set.Icc 0 T := by
    rw [Set.uIoc_of_le hT] at ht
    exact Set.Ioc_subset_Icc_self ht
  have h : HasSum (fun i => ∫ t in (0:ℝ)..T, L i (f t))
      (∫ t in (0:ℝ)..T, fiber p k (ket p (f t))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => D i)
      ?_ ?_ ?_ ?_ ?_
    · exact fun i => ((L i).continuous.comp hf).aestronglyMeasurable
    · intro i
      refine Filter.Eventually.of_forall fun t ht => ?_
      change ‖piece p k (ket p (f t)) i‖ ≤ _
      rw [norm_piece]
      exact (hm t (hi t ht)).F_bound p i
    · exact Filter.Eventually.of_forall fun _ _ => hs
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun t ht =>
        (summable_piece p k ((hm t (hi t ht)).regular p)).hasSum
  rw [fiber, ← h.tsum_eq]
  exact tsum_congr fun i => ((L i).intervalIntegral_comp_comm (hf.intervalIntegrable 0 T)).symm

theorem momentumNorm_integral_le (hT : 0 ≤ T) (hf : Continuous f)
    (hm : ∀ t ∈ Set.Icc 0 T, LR.Approx a b M (f t))
    (hb : ∀ t ∈ Set.Icc 0 T, momentumNorm p k (f t) ≤ C) :
    momentumNorm p k (∫ t in (0:ℝ)..T, f t) ≤ C * T := by
  rw [momentumNorm_eq_fiber p k (regular_ket_integral p hT hf hm),
    fiber_ket_integral p k hT hf hm]
  have hh (t : ℝ) (ht : t ∈ Set.uIoc 0 T) : ‖fiber p k (ket p (f t))‖ ≤ C := by
    rw [Set.uIoc_of_le hT] at ht
    have ht' := Set.Ioc_subset_Icc_self ht
    rw [← momentumNorm_eq_fiber p k ((hm t ht').regular p)]
    exact hb t ht'
  simpa only [sub_zero, abs_of_nonneg hT] using
    intervalIntegral.norm_integral_le_of_norm_le_const hh

end Hubbard.Line
