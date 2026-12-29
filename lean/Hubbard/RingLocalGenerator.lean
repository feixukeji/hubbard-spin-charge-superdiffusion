module

public import Hubbard.RingLocalGeneratorMean

/-! # Joint marked and unmarked local generator on a single trace -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line.RingLocalGenerator
open RingMarked Finset
open Insertion (axes e)

variable (p : Model)

def target (b : Bool) : AuxSplit.Mat ℂ :=
  if b then (ordinaryEdge p / (2 * susceptibility p .spin) : ℝ) • e .z
  else (1/2 : ℂ) • squares

theorem generator_bound (hh : p.h = 0) (hβ : 0 < p.β) (hu : p.U ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 8 ≤ n → ∀ b : Bool,
      ‖generator p n b - target p b‖ ≤ C / ((2*n : ℕ) : ℝ) := by
  obtain ⟨C, hC, hc⟩ := unmarked_bound p hh
  obtain ⟨D, _, hd⟩ := RingDrift.drift_bound p hh hβ hu
  refine ⟨max C D, hC.trans_le (le_max_left ..), ?_⟩
  intro n inst hn b
  cases b
  · exact (hc n hn).trans (div_le_div_of_nonneg_right (le_max_left ..) (by positivity))
  · rw [generator_marked]
    exact (hd n hn).trans (div_le_div_of_nonneg_right (le_max_right ..) (by positivity))

theorem entry_le (A : AuxSplit.Mat ℂ) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (WithLp.toLp 2 (Pi.single j 1))
  simpa [Matrix.mulVec_single_one] using (PiLp.norm_apply_le _ i).trans h

/-- One constant covers both choices of the current insertion and all
auxiliary entries. The matrices on the left are the actual physical `W'`. -/
theorem limit (hh : p.h = 0) (hβ : 0 < p.β) (hu : p.U ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n], 8 ≤ n → ∀ (i j : Fin 2) (b : Bool),
      ‖(susceptibility p .spin : ℂ)⁻¹ *
          (observe p b (V p n 0 1 2 i j) + observe p b (V p n 0 2 2 i j) +
            ∑ r ∈ Ico 1 n, ∑ u, observe p b (V p n 0 1 1 i u * V p n r 1 1 u j)) -
        (if b then (ordinaryEdge p / (2 * susceptibility p .spin) : ℝ) • e .z
         else (1/2 : ℂ) • (∑ a ∈ axes, e a * e a)) i j‖ ≤
        C / ((2*n : ℕ) : ℝ) := by
  obtain ⟨C, hC, h⟩ := generator_bound p hh hβ hu
  refine ⟨C, hC, ?_⟩
  intro n inst hn i j b
  rw [generator_entry]
  exact (entry_le (generator p n b - target p b) i j).trans (h n hn b)

end Hubbard.Line.RingLocalGenerator
