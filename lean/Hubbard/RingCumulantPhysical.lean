module

public import Hubbard.RingCumulantMoment
public import Hubbard.LineRingWindowFamily
public import Hubbard.SectorJensenAverage

/-!
# Centred translation sums of actual local observables

All moments are computed in the unrestricted finite periodic Gibbs
state. No condition on self-adjointness of the observable is needed.
-/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator Fin.CommRing
namespace Hubbard.Line
open Fock CARTrace RingWindow Sector

variable (p : Model) {n R : ℕ} [NeZero n] {A : Chain.Space (2*n)} {B : ℝ}

theorem ring_center_moment (hA : A ∈ evenAlg annihilator {i | pos (addSite (2*n) i) ∈ box R})
    (hB : ‖A‖ ≤ B) (k : ℕ) :
    ‖ringExpect p (centerSum p A ^ k)‖ ≤
      ringMomentCost p R (2*B) k * ((2*n:ℕ):ℝ)^(k/2) := by
  have he : center p A ∈ evenAlg annihilator {i | pos (addSite (2*n) i) ∈ box R} :=
    sub_mem hA ((evenAlg _ _).smul_mem (one_mem _) _)
  have hb := (center_bound p A).trans (mul_le_mul_of_nonneg_left hB (by norm_num))
  have h := ring_moment_bound p (NeZero.pos n) (family p he hb (center_zero p A)) k
  rw [sum_cast (fun i => ringShift i (center p A))] at h
  exact h

theorem ring_average_sixth (hA : A ∈ evenAlg annihilator {i | pos (addSite (2*n) i) ∈ box R})
    (hB : ‖A‖ ≤ B) :
    ‖ringExpect p (average p A ^ 6)‖ ≤ ringSixthCost p R (2*B) / ((2*n:ℕ):ℝ)^3 := by
  have h : ‖ringExpect p (centerSum p A ^ 6)‖ ≤
      ringSixthCost p R (2*B) * ((2*n:ℕ):ℝ)^3 := ring_center_moment p hA hB 6
  rw [average_sixth_norm]
  refine (div_le_div_of_nonneg_right h (by positivity : 0 ≤ ((2*n:ℕ):ℝ)^6)).trans_eq ?_
  have hn := NeZero.pos n
  field_simp

end Hubbard.Line
