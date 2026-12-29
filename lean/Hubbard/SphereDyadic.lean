module

public import Hubbard.SphereDyadicBounds

/-! # Fourth moment of the dyadic sum of centered logarithmic stretches -/

@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Sphere
open TraceBrownian

namespace Dyadic

theorem bounds (j k : ℕ) {u : Row} (hu : u ≠ 0) :
    Fourth.Bounds (radius j k)
      (fun x => correction (radius j k) (dirs u x))
      (fun x => remaining (radius j k) (dirs u x))
      (fun x => amplitude (dirs u x))
      (fun x => velocity (radius j k) (dirs u x)) 32 k := by
  intro t ht _
  filter_upwards [ae_all_iff.mpr fun i => ae_unit_dir i u (radius j k) hu ht] with ω hω
  have hn : ∀ i, unit (dirs u (state (radius j k) t ω) i) := hω
  refine ⟨(correction_le j hn).trans (by norm_num), ?_, amplitude_sq_le hn, mixed_le j hn⟩
  exact (le_abs_self _).trans ((remaining_le j hn).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg k)))

theorem total_at_one (u : Row) (j k : ℕ) :
    (fun ω => total (radius j k) u (state (radius j k) 1 ω)) =
      (fun ω => ∑ i ∈ range k,
        (logLen (Matrix.vecMul u (TraceSystem.flow (2^(j+i)) 1 ω)) -
          ((2 : ℝ)^(j+i))^2 / 2) / (2 : ℝ)^(j+i)) := by
  funext ω
  rw [total, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [centered, lengthLog, row_state]
  simp only [state, radius, mul_one]

end Dyadic

open Hubbard.Sphere.Dyadic

/-- The same constant works for every unit initial row, starting scale
and number of scales. Each summand is centered at half its squared radius. -/
theorem stretch_dyadic :
    ∃ C > (0 : ℝ), ∀ u : Row, sqLen u = 1 → ∀ j k : ℕ, 1 ≤ j → 1 ≤ k →
      lpNorm (fun ω => ∑ i ∈ range k,
        (logLen (Matrix.vecMul u (TraceSystem.flow (2^(j+i)) 1 ω)) -
          ((2 : ℝ)^(j+i))^2 / 2) / (2 : ℝ)^(j+i)) 4 prob ≤ C * Real.sqrt (k : ℝ) := by
  obtain ⟨C, hC, h⟩ := fourth_moment 32 (by norm_num)
  refine ⟨C, hC, ?_⟩
  intro u hu j k _ hk
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hu' : u ≠ 0 := by
    intro he
    simp [he, sqLen] at hu
  have hr : ∀ i, 0 < radius j k i := radius_pos j
  rw [← total_at_one]
  exact h k hk (r := radius j k) _ _ _ _ _
    (evolves_total _ hr hu') (evolves_correction _ hr hu') (total_zero _ hu) (bounds j k hu')

end Hubbard.Sphere
