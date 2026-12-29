module

public import Hubbard.KMSStrip
import Mathlib.Analysis.Complex.Hadamard

/-!
# Uniqueness of the interpolation from one boundary

Rotate the horizontal strip and apply Hadamard's three-lines estimate to
the difference. A zero lower boundary forces the difference to vanish
inside the strip. Continuity then gives equality on the upper boundary.
-/

@[expose] public section
noncomputable section

open Complex.HadamardThreeLines

namespace Hubbard.Line.KMSStrip
variable {β : ℝ} {lo hi lo' hi' : ℝ → ℂ} {f g : ℂ → ℂ}

/-- A bounded strip function vanishing along the lower edge vanishes
everywhere on the closed strip. -/
theorem eq_zero (hf : KMSStrip β lo hi f) (hβ : 0 < β) (hl : ∀ t, lo t = 0) :
    Set.EqOn f 0 (closedStrip β) := by
  have hc : closure (openStrip β) = closedStrip β := by
    rw [openStrip, closedStrip, Complex.closure_preimage_im, closure_Ioo hβ.ne]
  have hd : DiffContOnCl ℂ f (openStrip β) :=
    ⟨hf.holomorphic, by rw [hc]; exact hf.continuous⟩
  let r : ℂ → ℂ := fun w => w * Complex.I
  have hrot : ∀ w, (r w).im = w.re := Complex.mul_I_im
  have hdiff : DiffContOnCl ℂ (f ∘ r) (verticalStrip 0 β) := by
    refine hd.comp (differentiable_id.mul_const Complex.I).diffContOnCl ?_
    intro w hw
    change (r w).im ∈ Set.Ioo (0:ℝ) β
    rw [hrot]
    exact hw
  obtain ⟨M, hm⟩ := hf.bounded
  have hb : BddAbove ((norm ∘ (f ∘ r)) '' verticalClosedStrip 0 β) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    apply hm (r w)
    change (r w).im ∈ Set.Icc (0:ℝ) β
    rw [hrot]
    exact hw
  have hzero : ∀ w ∈ Complex.re ⁻¹' {(0:ℝ)}, ‖(f ∘ r) w‖ ≤ 0 := by
    intro w hw
    have he : ((r w).re : ℂ) = r w := by
      simpa only [hrot, show w.re = 0 from hw, Complex.ofReal_zero, zero_mul, add_zero]
        using (r w).re_add_im
    rw [Function.comp_apply, ← he, hf.lower, hl, norm_zero]
  have htop : ∀ w ∈ Complex.re ⁻¹' {β}, ‖(f ∘ r) w‖ ≤ M := by
    intro w hw
    apply hm (r w)
    change (r w).im ∈ Set.Icc (0:ℝ) β
    rw [hrot, show w.re = β from hw]
    exact ⟨hβ.le, le_rfl⟩
  refine Set.EqOn.of_subset_closure (s := openStrip β) ?_ hf.continuous continuousOn_const
    (Set.preimage_mono Set.Ioo_subset_Icc_self) hc.ge
  intro z hz
  let w := -(z * Complex.I)
  have hwr : w.re = z.im := by simp [w]
  have hw : w ∈ verticalClosedStrip 0 β := by
    change w.re ∈ Set.Icc (0:ℝ) β
    rw [hwr]
    exact ⟨hz.1.le, hz.2.le⟩
  have he : r w = z := by simp [r, w, mul_assoc]
  have hstrong : 0 < 1 - (w.re - 0) / (β - 0) := by
    rw [hwr, sub_zero, sub_zero, sub_pos, div_lt_one hβ]
    exact hz.2
  have h := norm_le_interp_of_mem_verticalClosedStrip' hβ hw hdiff hb hzero htop
  rw [Real.zero_rpow hstrong.ne', zero_mul, Function.comp_apply, he] at h
  exact norm_le_zero_iff.mp h

theorem eqOn_of_lower (hf : KMSStrip β lo hi f) (hg : KMSStrip β lo' hi' g)
    (hβ : 0 < β) (hl : ∀ t, lo t = lo' t) : Set.EqOn f g (closedStrip β) := by
  intro z hz
  exact sub_eq_zero.mp ((hf.sub hg).eq_zero hβ (fun t => sub_eq_zero.mpr (hl t)) hz)

theorem upper_eq_of_lower (hf : KMSStrip β lo hi f) (hg : KMSStrip β lo' hi' g)
    (hβ : 0 < β) (hl : ∀ t, lo t = lo' t) (t : ℝ) : hi t = hi' t := by
  rw [← hf.upper t, ← hg.upper t]
  exact hf.eqOn_of_lower hg hβ hl (by simp [closedStrip, hβ.le])

end Hubbard.Line.KMSStrip

