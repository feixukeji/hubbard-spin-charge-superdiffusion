module

public import Hubbard.RingMarkRotation
public import Hubbard.RingSeamJoin
public import Hubbard.RingTestMatrix
public import Hubbard.LineSusceptibility
public import Hubbard.AuxReversal

/-!
# The ring derivative as a single marked insertion

Differentiation of the complete marked-site formula accounts for the
joining bond separately. Restoring the possible positions of the mark
cancels the factor of the ring length. This gives the coefficientwise
identity at all orders.
-/

@[expose] public section
noncomputable section
namespace Hubbard.RingSeries
open AuxSplit AuxTile AuxConvolution AuxRebuild AuxEnds AuxEndpoint Finset

variable {L : ℕ} [NeZero L] {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {c : Fin L → Spin → A} (U μ : ℝ)

theorem ring_derivative (hc : CAR c) (hL : 6 < L) (k : ℕ) :
    AuxEnds.deriv (hamiltonian c univ (Chain.ringBonds L) U μ 0) (ringTrace c U k) =
      close (times (correctedIns c U μ) (tiled c U)) k := by
  let H := hamiltonian c univ (Chain.ringBonds L) U μ 0
  let P (a : Fin L) := (mark (tile c U a) ⋆ᵢ tiled c U a) 0 L k
  have hb (a : Fin L) : AuxEnds.deriv H (Matrix.trace (P a)) =
      Matrix.trace (matrixDeriv (ham (read c a) U μ 0 L) (P a)) +
        AuxEnds.deriv (seam (read c a)) (Matrix.trace (P a)) := by
    rw [← trace_matrixDeriv,show H = _ from ham_seam c a U μ,AuxInsertion.deriv_add_ham,
      Matrix.trace_add,trace_matrixDeriv (seam _)]
  have hd : AuxEnds.deriv H (∑ a, Matrix.trace (P a)) =
      L • close (times (correctedIns c U μ) (tiled c U)) k := by
    rw [map_sum]
    simp_rw [hb]
    rw [sum_add_distrib,← count_mark U μ hc (by omega : 2 < L)]
    have hs : (∑ a, AuxEnds.deriv (seam (read c a)) (Matrix.trace (P a))) =
        close (times (fun a => pairSecond (read c a) U) (tiled c U)) k := seam_trace U hc hL k
    rw [hs]
    unfold close
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← Matrix.trace_add,← Matrix.trace_add]
    exact congrArg Matrix.trace (seam_complement U μ (read_car hc a) (l := 0) le_rfl k)
  have h₀ : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [ringTrace,map_smul]
  change (L:ℂ)⁻¹ • AuxEnds.deriv H (∑ a, Matrix.trace (P a)) = _
  rw [hd,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ h₀]

theorem low_conserved (hc : CAR c) (hu : U ≠ 0) (hL : 6 < L) {k : ℕ} (hk : k ≤ 3) :
    AuxEnds.deriv (hamiltonian c univ (Chain.ringBonds L) U μ 0) (ringTrace c U k) = 0 := by
  rw [ring_derivative U μ hc hL]
  refine sum_eq_zero fun a _ => ?_
  have hz : (times (correctedIns c U μ) (tiled c U)) a 0 L k = 0 := by
    unfold times product conv
    refine sum_eq_zero fun m hm => sum_eq_zero fun i hi => ?_
    have := mem_range.mp hi
    rw [correctedIns,residual_zero μ (read_car hc a) hu (mem_Icc.mp hm).1
      (mem_Icc.mp hm).2 (by omega),zero_mul]
  rw [hz,Matrix.trace_zero]

open Line RingTest Fock

def X (p : Model) (L k : ℕ) [NeZero L] : Chain.Space L :=
  (((Real.sqrt (susceptibility p .spin * L) : ℂ)⁻¹)^k) •
    ringTrace annihilator p.U k

theorem X_self (p : Model) (k : ℕ) : star (X p L k) = X p L k := by
  simp [X,ringTrace_self _ (car_chain L)]

theorem X_derivative (p : Model) (hf : p.h = 0) (hL : 6 < L) (k : ℕ) :
    derivative p (X p L k) =
      (((Real.sqrt (susceptibility p .spin * L) : ℂ)⁻¹)^k) •
        close (times (correctedIns (L := L) annihilator p.U p.μ) (tiled annihilator p.U)) k := by
  change AuxEnds.deriv (ringH p L) _ = _
  rw [X,map_smul,ringH,hf,ring_derivative p.U p.μ (car_chain L) hL]

theorem X_conserved (p : Model) (hf : p.h = 0) (hu : p.U ≠ 0)
    (hL : 6 < L) {k : ℕ} (hk : k ≤ 3) :
    derivative p (X p L k) = 0 := by
  change AuxEnds.deriv (ringH p L) _ = _
  rw [X,map_smul,ringH,hf,low_conserved p.U p.μ (car_chain L) hu hL hk,smul_zero]

end Hubbard.RingSeries
