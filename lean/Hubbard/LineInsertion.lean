module

public import Hubbard.LineTriple
public import Hubbard.LineTotalCorrelation
public import Hubbard.AuxSplit

/-!
# Auxiliary matrix insertion and the same-orbit Itô correction

The antisymmetric spin tensor contracts against the commutator of the first
two auxiliary matrices. The remaining current term cancels the current
part of the Yangian overlap. Reflection splits the static susceptibility
equally between the two half-lines when the origin has weight one half.
-/

@[expose] public section
noncomputable section
namespace Hubbard.Line.Insertion

def axes : Finset Axis := {.x, .y, .z}

theorem sum_axes {M : Type*} [AddCommMonoid M] (f : Axis → M) :
    ∑ a ∈ axes, f a = f .x + f .y + f .z := by
  simp [axes, add_assoc]

def basis : Axis → AuxSplit.Vec ℂ
  | .x => ![1, 0, 0]
  | .y => ![0, 1, 0]
  | .z => ![0, 0, 1]

/-- The three matrices `-i σᵃ/2` in Cartesian order. -/
def e (a : Axis) : Matrix (Fin 2) (Fin 2) ℂ := AuxSplit.aux (basis a)

theorem e_comm : e .x * e .y - e .y * e .x = e .z := by
  have hs : AuxSplit.Separated (basis .x) (basis .y) := fun _ _ => Commute.all _ _
  have hc : AuxSplit.cross (basis .x) (basis .y) = basis .z := by
    funext i
    fin_cases i <;> simp [AuxSplit.cross, AuxSplit.nextAxis, AuxSplit.prevAxis, basis]
  exact (AuxSplit.comm_aux hs).trans (congrArg AuxSplit.aux hc)

variable (p : Model)

/-- Each diagonal spin component vanishes separately, including at contact. -/
theorem current_spin_square_zero (hh : p.h = 0) (x : ℤ) (a : Axis) :
    state p (currentOp .spin x * (spinAxis a 0 * spinAxis a 0)) = 0 := by
  have h := (covariant_currentAxis x).triple p hh (covariant_spinAxis 0) (covariant_spinAxis 0) a a
  rw [show epsilonXY a a = 0 by cases a <;> rfl, zero_mul] at h
  exact h

theorem onsite_zero (hh : p.h = 0) (x : ℤ) :
    state p (currentOp .spin x * (∑ a ∈ axes, spinAxis a 0 * spinAxis a 0)) = 0 := by
  rw [Finset.mul_sum, map_sum]
  exact Finset.sum_eq_zero fun a _ => current_spin_square_zero p hh x a

theorem onsite_sum_zero (hh : p.h = 0) :
    (∑' x : ℤ, state p (currentOp .spin x * (∑ a ∈ axes, spinAxis a 0 * spinAxis a 0))) = 0 := by
  simp only [onsite_zero p hh, tsum_zero]

/-- The complex current sum is longitudinal. Reindex by `-x` to keep the
current at `x` in the first slot throughout. -/
theorem current_hasSum (hh : p.h = 0) (a : Axis) :
    HasSum (fun x : ℤ => state p (currentOp .spin x * currentAxis a 0))
      (if a = .z then (totalCorr p .spin 0 : ℂ) else 0) := by
  by_cases ha : a = .z
  · subst a
    rw [ite_eq_left rfl]
    have hi := lineCurrent_inner p .spin 0 0
    rw [sub_zero] at hi
    have he : (∑' x : ℤ, currentCorr p .spin x 0) = (totalCorr p .spin 0 : ℂ) := by
      rw [← hi, inner_self_eq_norm_sq_to_K, ← lineCurrent_norm_sq p .spin 0, Complex.ofReal_pow]
      rfl
    rw [← he]
    refine ((Equiv.neg ℤ).hasSum_iff.mpr (summable_currentCorr p .spin 0).hasSum).congr_fun
      fun x => ?_
    simpa only [currentAxis_z, flow_zero, zero_sub, Function.comp_apply, Equiv.neg_apply] using
      currentCorr_sub p .spin x 0 0
  · have h (x : ℤ) : state p (currentOp .spin x * currentAxis a 0) = 0 := by
      simpa only [currentAxis_z, ite_eq_right (Ne.symm ha)] using
        state_currentAxis_mul_currentAxis p hh .z a x 0
    simp only [h, ite_eq_right ha]
    exact hasSum_zero

theorem current_sum (hh : p.h = 0) (a : Axis) :
    (∑' x : ℤ, state p (currentOp .spin x * currentAxis a 0)) =
      if a = .z then (totalCorr p .spin 0 : ℂ) else 0 :=
  (current_hasSum p hh a).tsum_eq

theorem spin_pair_term (hβ : 0 < p.β) (hh : p.h = 0) (hu : p.U ≠ 0) :
    (∑ a ∈ axes, ∑ b ∈ axes, (∑' r : ℕ, ∑' x : ℤ,
      state p (currentOp .spin x * (spinAxis a 0 * spinAxis b ((r+1:ℕ):ℤ)))) • (e a * e b)) =
      (((ordinaryEdge p : ℂ) - (p.U : ℂ)⁻¹ * (totalCorr p .spin 0 : ℂ)) / 2) • e .z := by
  have ht (a b : Axis) := (triple p hβ hh hu a b).tsum_eq
  simp only [ht, sum_axes, epsilonXY, zero_div, zero_mul, zero_smul, zero_add, add_zero,
    neg_div, neg_mul, neg_smul]
  rw [← sub_eq_add_neg, ← smul_sub, e_comm, div_mul_eq_mul_div, one_mul]

theorem current_term (hh : p.h = 0) :
    (∑ a ∈ axes, (∑' x : ℤ, state p (currentOp .spin x * currentAxis a 0)) •
      ((2 * (p.U : ℂ))⁻¹ • e a)) =
      ((p.U : ℂ)⁻¹ * (totalCorr p .spin 0 : ℂ) / 2) • e .z := by
  simp only [sum_axes, current_sum p hh, reduceCtorEq, ite_true, ite_false, zero_mul, zero_smul,
    zero_add, smul_smul, mul_inv, div_eq_mul_inv]
  congr 1
  ring

/-- The full auxiliary insertion factor for the physical Hubbard current. -/
theorem insertion_factor (hβ : 0 < p.β) (hh : p.h = 0) (hu : p.U ≠ 0) :
    (susceptibility p .spin)⁻¹ •
      ((∑ a ∈ axes, ∑ b ∈ axes, (∑' r : ℕ, ∑' x : ℤ,
          state p (currentOp .spin x * (spinAxis a 0 * spinAxis b ((r+1:ℕ):ℤ)))) • (e a * e b)) +
       (∑ a ∈ axes, (∑' x : ℤ, state p (currentOp .spin x * currentAxis a 0)) •
          ((2 * (p.U : ℂ))⁻¹ • e a)) -
       (∑' x : ℤ, state p (currentOp .spin x * (∑ a ∈ axes, spinAxis a 0 * spinAxis a 0))) •
          ((1/8 : ℂ) • (1 : AuxSplit.Mat ℂ))) =
      (ordinaryEdge p / (2 * susceptibility p .spin) : ℝ) • e .z := by
  rw [spin_pair_term p hβ hh hu, current_term p hh, onsite_sum_zero p hh, zero_smul,
    sub_zero, ← add_smul, ← add_div, sub_add_cancel, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, Complex.coe_smul, smul_smul]
  congr 1
  ring

/-- The equal-time longitudinal two-point function on the same orbit. -/
def g (r : ℤ) : ℂ := state p (spinAxis .z 0 * spinAxis .z r)

theorem g_eq (r : ℤ) : g p r = lineCorr p .spin r 0 := by
  rw [lineCorr_op, flow_zero]
  rfl

theorem g_hasSum (hh : p.h = 0) : HasSum (g p) (susceptibility p .spin : ℂ) :=
  (spin_lineCorr_sum p hh 0).congr_fun (g_eq p)

theorem g_neg (r : ℤ) : g p (-r) = g p r := by
  rw [g_eq, g_eq, lineCorr_reflection]

theorem g_half (hh : p.h = 0) :
    (∑' i : ℕ, g p ((i+1:ℕ):ℤ)) + g p 0 / 2 = (susceptibility p .spin : ℂ) / 2 := by
  have hs := g_hasSum p hh
  have hp : Summable (fun i : ℕ => g p ((i:ℤ)+1)) :=
    hs.summable.comp_injective (i := fun i : ℕ => (i:ℤ)+1)
      (fun _ _ h => Int.ofNat_inj.mp (add_right_cancel h))
  have hn : HasSum (fun i : ℕ => g p (-((i:ℤ)+1))) (∑' i : ℕ, g p ((i:ℤ)+1)) :=
    hp.hasSum.congr_fun fun i => g_neg p _
  have he := hs.unique (HasSum.of_add_one_of_neg_add_one hp.hasSum hn)
  rw [he]
  simp only [Nat.cast_add, Nat.cast_one]
  ring

/-- The Itô correction on a single orbit, with half weight at zero separation. -/
theorem ito_correction (hh : p.h = 0) :
    (susceptibility p .spin)⁻¹ •
      ((∑ a ∈ axes, (∑' i : ℕ, g p ((i+1:ℕ):ℤ)) • (e a * e a)) +
        (g p 0 / 2) • (∑ a ∈ axes, e a * e a)) =
      (1/2 : ℂ) • (∑ a ∈ axes, e a * e a) := by
  rw [← Finset.smul_sum, ← add_smul, g_half p hh, ← Complex.coe_smul, Complex.ofReal_inv,
    smul_smul, ← mul_div_assoc, inv_mul_cancel₀
      (Complex.ofReal_ne_zero.mpr (susceptibility_pos p .spin).ne')]

end Hubbard.Line.Insertion
