module

public import Hubbard.LineRotationCovariant
public import Hubbard.YangianOverlapIdentity
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The ordered current–spin–spin sum

Spin rotations reduce each Cartesian component pointwise to the
antisymmetric spin pair in the Yangian. A translation places the current
at the origin without moving it past either spin factor. The finite probe
estimate gives a summable majorant in both spatial indices.
-/

@[expose] public section
noncomputable section
open Filter Topology
namespace Hubbard.Line
open Rotation

def epsilonXY : Axis → Axis → ℂ
  | .x, .y => 1
  | .y, .x => -1
  | _, _ => 0

variable (p : Model)

private theorem phase_twice_zero (hh : p.h = 0) {X : ChainAlg}
    (h : spinRotation phaseRot (spinRotation phaseRot X) = -X) : state p X = 0 := by
  have he := state_spinRotation p hh phaseRot (spinRotation phaseRot X)
  rw [h, map_neg, state_spinRotation p hh] at he
  exact neg_eq_self.mp he

/-- The longitudinal component of an invariant rank-three tensor.
The three observables are multiplied in their original order. -/
theorem Covariant.triple {A B C : Axis → ChainAlg} (hA : Covariant A) (hh : p.h = 0)
    (hB : Covariant B) (hC : Covariant C) (a b : Axis) :
    state p (A .z * (B a * C b)) =
      epsilonXY a b * state p (A .z * (B .x * C .y)) := by
  have hd (d : Axis) : state p (A .z * (B d * C d)) = 0 := by
    rw [← state_spinRotation p hh swapRot]
    apply phase_twice_zero p hh
    cases d <;> simp only [map_mul, hA.sz, hA.px, hA.py, hB.sx, hB.sy, hB.sz,
      hC.sx, hC.sy, hC.sz, hB.px, hB.py, hB.pz, hC.px, hC.py, hC.pz,
      neg_mul, mul_neg, neg_neg]
  have hyx : state p (A .z * (B .y * C .x)) = -state p (A .z * (B .x * C .y)) := by
    rw [← state_spinRotation p hh phaseRot (A .z * (B .y * C .x))]
    simp only [map_mul, hA.pz, hB.py, hC.px, neg_mul, mul_neg, map_neg]
  cases a <;> cases b <;> simp only [epsilonXY, hd, hyx, zero_mul, one_mul, neg_one_mul]
  all_goals
    apply phase_twice_zero p hh
    simp only [map_mul, map_neg, hA.pz, hB.px, hB.py, hB.pz, hC.px, hC.py, hC.pz,
      neg_mul, mul_neg]

theorem triple_eq_probeLimit (hh : p.h = 0) (a b : Axis) (i : ℕ) (x : ℤ) :
    state p (currentOp .spin x * (spinAxis a 0 * spinAxis b ((i+1:ℕ):ℤ))) =
      epsilonXY a b / 2 * probeLimit p (i+1) (-x) := by
  have ht := (covariant_currentAxis x).triple p hh (covariant_spinAxis 0)
    (covariant_spinAxis ((i+1:ℕ):ℤ))
  simp only [currentAxis_z] at ht
  rw [probeLimit_eq p (i+1) x, add_neg_cancel, lineProbe, zero_add, COp_eq_axis, mul_sub,
    map_sub, ht a b, ht .y .x, show epsilonXY .y .x = -1 from rfl]
  ring

theorem probeLimit_tail (i : ℕ) (z : ℤ) :
    ‖probeLimit p i z‖ ≤ bandRate p ^ i * bandRate p ^ z.natAbs * (8 / rate p) :=
  le_of_tendsto (probeAverage_limit p i z).norm
    (Eventually.of_forall fun L => probeAverage_tail p L i z)

/-- Absolute convergence on the product index set, including the near-diagonal terms. -/
theorem summable_triple_norm (hh : p.h = 0) (a b : Axis) :
    Summable (fun ix : ℕ × ℤ =>
      ‖state p (currentOp .spin ix.2 * (spinAxis a 0 * spinAxis b ((ix.1+1:ℕ):ℤ)))‖) := by
  have hp := (bandRate_pos p).le
  have hi : Summable (fun i : ℕ => bandRate p ^ (i+1)) :=
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one hp (bandRate_lt_one p))
  have hs := hi.mul_of_nonneg (hasSum_bandRate p).summable
    (fun _ => pow_nonneg hp _) (fun _ => pow_nonneg hp _)
  have h : Summable (fun ix : ℕ × ℤ => probeLimit p (ix.1+1) (-ix.2)) := by
    refine (hs.mul_right (8 / rate p)).of_norm_bounded fun ix => ?_
    simpa only [Int.natAbs_neg] using probeLimit_tail p (ix.1+1) (-ix.2)
  exact (h.mul_left (epsilonXY a b / 2)).norm.congr fun ix =>
    congrArg norm (triple_eq_probeLimit p hh a b ix.1 ix.2).symm

theorem summable_triple_abs (hh : p.h = 0) (a b : Axis) :
    Summable (fun i : ℕ => ∑' x : ℤ,
      ‖state p (currentOp .spin x * (spinAxis a 0 * spinAxis b ((i+1:ℕ):ℤ)))‖) :=
  (summable_triple_norm p hh a b).prod

theorem triple_row (hh : p.h = 0) (a b : Axis) (i : ℕ) :
    (∑' x : ℤ, state p (currentOp .spin x * (spinAxis a 0 * spinAxis b ((i+1:ℕ):ℤ)))) =
      epsilonXY a b / 2 * yangianCoeff p i := by
  simp_rw [triple_eq_probeLimit p hh a b i]
  rw [tsum_mul_left, ← probeLimit_succ]
  exact congrArg (epsilonXY a b / 2 * ·) ((Equiv.neg ℤ).tsum_eq (probeLimit p (i+1)))

/-- Equation (triple) with the current in the first slot of the Gibbs product. -/
theorem triple (_hβ : 0 < p.β) (hh : p.h = 0) (hu : p.U ≠ 0) (a b : Axis) :
    HasSum (fun i : ℕ => ∑' x : ℤ,
      state p (currentOp .spin x * (spinAxis a 0 * spinAxis b ((i+1:ℕ):ℤ))))
      (epsilonXY a b / 2 * ((ordinaryEdge p : ℂ) - (p.U : ℂ)⁻¹ * (totalCorr p .spin 0 : ℂ))) := by
  have hc : inner ℂ (lineCurrent p .spin 0) (lineCurrent p .spin 0) =
      (totalCorr p .spin 0 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ← lineCurrent_norm_sq p .spin 0, Complex.ofReal_pow]
    rfl
  have he := cutY_overlap_eq p hh hu
  rw [cutY_overlap, one_div, hc] at he
  have hs := (summable_yangianCoeff p).hasSum
  rw [eq_sub_of_add_eq he] at hs
  exact (hs.mul_left (epsilonXY a b / 2)).congr_fun (triple_row p hh a b)

end Hubbard.Line
