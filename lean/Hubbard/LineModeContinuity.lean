module

public import Hubbard.LineModeShift
public import Hubbard.LineCurrentOrbit

/-!
# The continuity equation in each momentum space

For the spin and charge currents of the microscopic Hamiltonian,
the time derivative of the density mode is a scalar multiple of the
current mode. This gives exact conservation at zero wave number and
a time-independent bound on the integrated current away from it.
-/

@[expose] public section
noncomputable section

open MeasureTheory
namespace Hubbard.Line
variable (p : Model) (q : Channel) (k : ℝ)

def densityMode := vector p k (local_mem_span p (densityAt_local q 0))
def currentMode := vector p k (local_mem_span p (currentAt_local q 0))

theorem vector_currentAt (x : ℤ) :
    vector p k (local_mem_span p (currentAt_local q x)) = phase k (-x) • currentMode p q k := by
  rw [currentMode, ← vector_translate]
  apply vector_congr
  change currentOp q x = translate x (currentOp q 0)
  rw [translate_currentOp, zero_add]

theorem vector_densityAt (x : ℤ) :
    vector p k (local_mem_span p (densityAt_local q x)) = phase k (-x) • densityMode p q k := by
  rw [densityMode, ← vector_translate]
  apply vector_congr
  change densityOp q x = translate x (densityOp q 0)
  rw [translate_densityOp, zero_add]

theorem densityMode_generator :
    Complex.I • vector p k (local_mem_span p ((densityAt_local q 0).delta_local p)) =
      (phase k 1 - 1) • currentMode p q k := by
  have he := vector_congr p k
    ((lineSpan p).smul_mem Complex.I (local_mem_span p ((densityAt_local q 0).delta_local p)))
    ((lineSpan p).sub_mem (local_mem_span p (currentAt_local q (0-1)))
      (local_mem_span p (currentAt_local q 0))) (densityOp_delta p q 0)
  rw [vector_smul p k (local_mem_span p ((densityAt_local q 0).delta_local p)),
    vector_sub p k (local_mem_span p (currentAt_local q (0-1))) (local_mem_span p (currentAt_local q 0)),
    vector_currentAt p q k (0-1), zero_sub, neg_neg] at he
  rw [he, sub_smul, one_smul]
  rfl

theorem densityMode_derivative (t : ℝ) :
    HasDerivAt (fun s => modeFlow p k s (densityMode p q k))
      ((phase k 1 - 1) • modeFlow p k t (currentMode p q k)) t := by
  rw [← map_smul, ← densityMode_generator, map_smul]
  exact (densityAt_local q 0).hasDerivAt_modeFlow p k t

theorem mode_continuity_integral (t : ℝ) :
    (phase k 1 - 1) • integrated (fun s => modeFlow p k s (currentMode p q k)) t =
      modeFlow p k t (densityMode p q k) - densityMode p q k := by
  have hc := (continuous_modeFlow p k (currentMode p q k)).const_smul (phase k 1 - 1)
  rw [integrated, ← intervalIntegral.integral_smul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => densityMode_derivative p q k s) (hc.intervalIntegrable 0 t), modeFlow_zero]

theorem densityMode_conserved (t : ℝ) :
    modeFlow p 0 t (densityMode p q 0) = densityMode p q 0 := by
  apply sub_eq_zero.mp
  rw [← mode_continuity_integral, phase_zero_left, sub_self, zero_smul]

theorem integrated_mode_bound (t : ℝ) :
    ‖phase k 1 - 1‖ * ‖integrated (fun s => modeFlow p k s (currentMode p q k)) t‖ ≤
      2 * ‖densityMode p q k‖ := by
  rw [← norm_smul, mode_continuity_integral, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((modeFlow p k t).norm_map _).le le_rfl)

end Hubbard.Line
