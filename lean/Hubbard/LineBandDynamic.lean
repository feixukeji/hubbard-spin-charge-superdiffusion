module

public import Hubbard.LineBandTransfer
public import Hubbard.LineBandBound

/-!
# Dynamical four-point factorization on the infinite chain

The radius depends on the maximum of the spatial displacement and the
translation. This permits summation of the discarded operator error on
the entire lattice. All constants are uniform in the second displacement.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line
open CARTrace

namespace BandApprox

variable {p : Model} {t M : ℝ} {A B : ChainAlg} {r s : ℤ} {R : ℕ} {D : Finset ℤ}

theorem four_point (ha : BandApprox p t M A) (hb : BandApprox p t M B)
    (hs : (0 ≤ r ∧ 0 ≤ s) ∨ (r ≤ 0 ∧ s ≤ 0)) (hr : 36 ≤ r.natAbs)
    (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (r.natAbs:ℝ)) (z : ℤ) :
    ‖pairAt p (A * translate r B) (A * translate s B) z -
        pairAt p A A z * pairAt p B B (z+s-r)‖ ≤
      bandRate p ^ r.natAbs * bandRate p ^ z.natAbs * (800 * M^4) := by
  let n := max r.natAbs z.natAbs / 48
  obtain ⟨U,hu,hu0,huM,he⟩ := ha.approx n
  obtain ⟨V,hv,hv0,hvM,hf⟩ := hb.approx n
  have hM := (norm_nonneg _).trans ha.bound
  have hp := bandRate_pos p
  have hd := mul_le_mul_of_nonneg_left (light_cone_bandRate p (n := z.natAbs) ht) hM
  have h₁ := four_change p ha.bound hb.bound huM hvM (he.trans hd) (hf.trans hd) r s z
  have h₂ := pairAt_four_max p hu (evenAlg_le hv) hu hv hu0 hv0 hu0 hv0 hs z
    (by unfold n; omega)
  have h₃ : 772 * ‖U‖ * ‖V‖ * ‖U‖ * ‖V‖ ≤ 772 * M * M * M * M := by
    gcongr
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  refine ((norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₄)).trans ?_
  refine le_trans (le_of_eq (show _ = bandRate p ^ r.natAbs * bandRate p ^ z.natAbs *
    (796 * M^4) by ring)) ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num)
    (pow_nonneg hM 4)) (by positivity)

theorem four_point_sum (ha : BandApprox p t M A) (hb : BandApprox p t M B)
    (hs : (0 ≤ r ∧ 0 ≤ s) ∨ (r ≤ 0 ∧ s ≤ 0)) (hg : R ≤ r.natAbs) (hr : 36 ≤ R)
    (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (R:ℝ)) :
    let f := fun z => pairAt p (A * translate r B) (A * translate s B) z -
      pairAt p A A z * pairAt p B B (z+s-r)
    Summable f ∧ (∑' z : ℤ, ‖f z‖) ≤ bandRate p ^ R * bandMass p * (800 * M^4) := by
  obtain ⟨hsum,hbound⟩ := band_sum p (ha.four_point hb hs (hr.trans hg)
    (ht.trans (Nat.cast_le.mpr hg)))
  exact ⟨hsum,hbound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (bandRate_pos p).le (bandRate_lt_one p).le hg)
    (bandMass_pos p).le) (by positivity))⟩

theorem factor (ha : BandApprox p t M A) (hb : BandApprox p t M B)
    (v : ℤ → ℂ) (hs : ∀ r ∈ D, ∀ s ∈ D, (0 ≤ r ∧ 0 ≤ s) ∨ (r ≤ 0 ∧ s ≤ 0))
    (hg : ∀ r ∈ D, R ≤ r.natAbs) (hr : 36 ≤ R)
    (ht : 96 * (8 * Real.exp 1 * |t|) ≤ (R:ℝ)) :
    |momentumNorm p 0 (bandProduct D v A B)^2 -
      bandRealIntegral (fun k => ‖bandPolynomial D v k‖^2 * momentumNorm p k A ^ 2 *
        momentumNorm p (-k) B ^ 2)| ≤
        (∑ i ∈ D, ‖v i‖)^2 * (bandRate p ^ R * bandMass p * (800*M^4)) :=
  band_factor v ha.summable hb.summable fun r hr' s hs' =>
    ha.four_point_sum hb (hs r hr' s hs') (hg r hr') hr ht

end BandApprox
end Hubbard.Line