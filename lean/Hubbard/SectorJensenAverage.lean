module

public import Hubbard.SectorJensen
public import Hubbard.SectorJensenInvariance
public import Hubbard.RingCumulant

/-!
# The projected Gibbs expectation of the normalized translation average

At length L the test operator is the sum of all L translates of the
centered observable divided by L. The bound retains the sixth power
of the length and the exact Gibbs probability of the projection.
-/

@[expose] public section
noncomputable section

open scoped Fin.CommRing Matrix Matrix.Norms.L2Operator
namespace Hubbard.Sector
open Thermal Line

variable {L : ℕ} (p : Model) {P A : Chain.Space L}

def conditioned (P A : Chain.Space L) := expect p.β (ringH p L) P A

def center (A : Chain.Space L) := A - ringExpect p A • (1 : Chain.Space L)

theorem center_zero (A : Chain.Space L) : ringExpect p (center p A) = 0 := by
  have h : ringExpect p (center p A) =
      ringExpect p A - ringExpect p A * ringExpect p (1 : Chain.Space L) := by
    simp only [center, ringExpect, gibbs, mul_sub, mul_smul_comm, Matrix.trace_sub,
      Matrix.trace_smul, sub_div, smul_eq_mul, mul_div_assoc]
  rw [h,ringExpect_unit,mul_one,sub_self]

theorem center_bound (A : Chain.Space L) : ‖center p A‖ ≤ 2 * ‖A‖ := by
  rw [center,two_mul]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul,norm_one,mul_one]
  exact ringExpect_contract p A

theorem center_self (hA : star A = A) : star (center p A) = center p A := by
  have hw := boltzmann_selfAdjoint (RingWindow.ring_self p L) p.β
  have he : star (ringExpect p A) = ringExpect p A := by
    rw [ringExpect,gibbs,partition,star_div₀,← Matrix.trace_conjTranspose,
      ← Matrix.trace_conjTranspose,← Matrix.star_eq_conjTranspose,← Matrix.star_eq_conjTranspose,
      star_mul,hA,hw,Matrix.trace_mul_comm]
  rw [center,star_sub,hA,star_smul,star_one,he]

variable [NeZero L]

structure IsSector (P : Chain.Space L) : Prop extends Projection (ringH p L) P where
  shift : ∀ a : Fin L, ringShift a P = P

def centerSum (A : Chain.Space L) := ∑ i : Fin L, ringShift i (center p A)

def average (A : Chain.Space L) := ((L:ℂ)⁻¹) • centerSum p A

theorem average_eq (A : Chain.Space L) :
    average p A = ((L:ℂ)⁻¹) • (∑ i : Fin L, ringShift i A) - ringExpect p A • (1:Chain.Space L) := by
  have hL : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  simp only [average,centerSum,center,map_sub,map_smul,map_one,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_sub,← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul,← mul_assoc,inv_mul_cancel₀ hL,one_mul]

theorem average_self (hA : star A = A) : star (average p A) = average p A := by
  simp only [average,centerSum,star_smul,star_inv₀,star_natCast,star_sum,
    ← map_star,center_self p hA]

theorem average_sixth_norm (A : Chain.Space L) :
    ‖ringExpect p (average p A ^ 6)‖ = ‖ringExpect p (centerSum p A ^ 6)‖ / (L:ℝ)^6 := by
  have hs (z : ℂ) (X : Chain.Space L) : ringExpect p (z • X) = z * ringExpect p X := by
    simp only [ringExpect,gibbs,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,mul_div_assoc]
  rw [average,smul_pow,hs,norm_mul,norm_pow,norm_inv,Complex.norm_natCast,inv_pow,
    div_eq_mul_inv,mul_comm]

variable {p}

theorem IsSector.conditioned_shift (h : IsSector p P) (i : Fin L) (A : Chain.Space L) :
    conditioned p P (ringShift i A) = conditioned p P A := by
  have he := ringShift_expect p i (P*A)
  rw [map_mul,h.shift] at he
  exact congrArg (· / ringExpect p P) he

theorem IsSector.conditioned_average (h : IsSector p P) (hp : 0 < (ringExpect p P).re)
    (A : Chain.Space L) :
    conditioned p P (average p A) = conditioned p P A - ringExpect p A := by
  let f := functional h.toProjection (RingWindow.ring_self p L) p.β
  have hL : (L:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have h₁ : f 1 = 1 := expect_one hp
  have hi (i : Fin L) : f (ringShift i A) = f A := h.conditioned_shift i A
  change f _ = f _ - _
  rw [average_eq,map_sub,map_smul,map_smul,map_sum,h₁]
  simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    smul_eq_mul,mul_one,← mul_assoc,inv_mul_cancel₀ hL,one_mul]

/-- The sector Jensen inequality, with no condition on the commutator of A and P. -/
theorem IsSector.jensen (h : IsSector p P) (hp : 0 < (ringExpect p P).re)
    (hA : star A = A) :
    ‖conditioned p P A - ringExpect p A‖^6 ≤
      (ringExpect p (average p A ^ 6)).re / (ringExpect p P).re := by
  rw [← h.conditioned_average hp]
  exact h.toProjection.sixth (RingWindow.ring_self p L) hp (average_self p hA)

theorem IsSector.jensen_sum (h : IsSector p P) (hp : 0 < (ringExpect p P).re)
    (hA : star A = A) :
    ‖conditioned p P A - ringExpect p A‖^6 ≤
      ‖ringExpect p (centerSum p A ^ 6)‖ / (L:ℝ)^6 / (ringExpect p P).re := by
  rw [← average_sixth_norm]
  exact (h.jensen hp hA).trans (div_le_div_of_nonneg_right (Complex.re_le_norm _) hp.le)

end Hubbard.Sector
