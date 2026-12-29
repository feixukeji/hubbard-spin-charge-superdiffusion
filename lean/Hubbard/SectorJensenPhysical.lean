module

public import Hubbard.SectorJensenParity
public import Hubbard.SectorJensenLimit
public import Hubbard.RingCumulantPhysical

/-!
# From the ring cumulant estimate to arbitrary local matrix elements

The self-adjoint estimate applies to two even matrices on the original
support. Projection onto a longitudinal sector preserves parity, so the
argument also applies to uncentered, odd or non-self-adjoint inputs.
-/

@[expose] public section
noncomputable section

open scoped Fin.CommRing Matrix.Norms.L2Operator
namespace Hubbard.Sector
open Line Fock CARTrace Thermal

variable {p : Model} {c B : ℝ} {L n R : ℕ}

theorem IsSector.even_bound [NeZero n] {P A : Chain.Space (2*n)}
    (h : IsSector p P) (hc : 0 < c)
    (hp : c / (((2*n:ℕ):ℝ)+1)^2 ≤ (ringExpect p P).re) (ha : star A = A)
    (he : A ∈ evenAlg annihilator {i | pos (addSite (2*n) i) ∈ box R})
    (hb : ‖A‖ ≤ B) :
    ‖conditioned p P A - ringExpect p A‖^6 ≤
      (4 * ringSixthCost p R (2*B) / c) / ((2*n:ℕ):ℝ) :=
  h.sixth_rate hc (ringSixthCost_nonneg p
    (mul_nonneg (by norm_num) ((norm_nonneg A).trans hb)) _) hp ha
    (ring_center_moment p he hb 6)

def difference (p : Model) (P : Chain.Space L) : Chain.Space L →ₗ[ℂ] ℂ where
  toFun A := conditioned p P A - ringExpect p A
  map_add' A D := by
    simp only [conditioned,expect,ringExpect,gibbs,mul_add,Matrix.trace_add,add_div]
    ring
  map_smul' z A := by
    simp only [conditioned,expect,ringExpect,gibbs,mul_smul_comm,Matrix.trace_smul,
      smul_eq_mul,RingHom.id_apply,mul_div_assoc,mul_sub]

theorem norm_of_four_eq {x y z : ℂ} (h : y - Complex.I * z = 4 * x) :
    ‖x‖ ≤ max ‖y‖ ‖z‖ := by
  have h₁ := norm_sub_le y (Complex.I * z)
  rw [h,norm_mul,norm_mul,Complex.norm_I,one_mul] at h₁
  have h₄ : ‖(4:ℂ)‖ = 4 := by norm_num
  rw [h₄] at h₁
  linarith [le_max_left ‖y‖ ‖z‖,le_max_right ‖y‖ ‖z‖,norm_nonneg x]

/-- The full estimate for a matrix in the local CAR algebra on the even ring. -/
theorem IsSector.local_bound [NeZero n] {P A : Chain.Space (2*n)} (h : IsSector p P)
    (hf : flip (2*n) P = P) (hc : 0 < c)
    (hp : c / (((2*n:ℕ):ℝ)+1)^2 ≤ (ringExpect p P).re)
    (ha : A ∈ evenSupp n (box R : Set ℤ)) (hb : ‖A‖ ≤ B) :
    ‖conditioned p P A - ringExpect p A‖^6 ≤
      (4 * ringSixthCost p R (2*(4*B)) / c) / ((2*n:ℕ):ℝ) := by
  let W := A + flip (2*n) A
  let Y := W + star W
  let Z := Complex.I • (W - star W)
  let f := difference p P
  have hW : W ∈ evenAlg annihilator {i | pos (addSite (2*n) i) ∈ box R} :=
    even_part_mem ha
  have hw : ‖W‖ ≤ 2 * B := by
    exact (norm_add_le _ _).trans (by rw [StarAlgEquiv.norm_map,two_mul B]; exact add_le_add hb hb)
  have hy : star Y = Y := by unfold Y; rw [star_add,star_star,add_comm]
  have hz : star Z = Z := by
    unfold Z
    rw [star_smul,star_sub,star_star,Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  have hy' : ‖Y‖ ≤ 4 * B := by
    exact (norm_add_le _ _).trans (by rw [norm_star]; linarith)
  have hz' : ‖Z‖ ≤ 4 * B := by
    rw [show Z = Complex.I • (W-star W) from rfl,norm_smul,Complex.norm_I,one_mul]
    exact (norm_sub_le _ _).trans (by rw [norm_star]; linarith)
  have hwf : f W = f A + f A := by
    have he : f (flip (2*n) A) = f A := by
      change conditioned p P (flip (2*n) A) -
        ringExpect p (flip (2*n) A) = conditioned p P A - ringExpect p A
      have he : conditioned p P (flip (2*n) A) = conditioned p P A := by
        have he' := flip_expect p (P*A)
        rw [map_mul,hf] at he'
        exact congrArg (· / ringExpect p P) he'
      rw [he,flip_expect]
    exact (map_add f A _).trans (congrArg (f A + ·) he)
  have h4 : f Y - Complex.I * f Z = 4 * f A := by
    unfold Y Z
    rw [map_add,map_smul,map_sub,smul_eq_mul,← mul_assoc,Complex.I_mul_I,hwf]
    ring
  change ‖f A‖ ^ 6 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_of_four_eq h4) 6).trans ?_
  rcases le_total ‖f Y‖ ‖f Z‖ with hle | hle
  · rw [max_eq_right hle]
    exact h.even_bound hc hp hz ((evenAlg _ _).smul_mem (sub_mem hW (star_mem hW)) _) hz'
  · rw [max_eq_left hle]
    exact h.even_bound hc hp hy (add_mem hW (star_mem hW)) hy'

/-- The full estimate for a matrix in the local CAR algebra on the even ring. -/
theorem local_bound [NeZero n] {A : Chain.Space (2*n)} (s q : Bool) (hc : 0 < c)
    (hp : c / (((2*n:ℕ):ℝ)+1)^2 ≤ (ringExpect p (zeroProjection s q (2*n))).re)
    (ha : A ∈ evenSupp n (box R : Set ℤ)) (hb : ‖A‖ ≤ B) :
    ‖conditioned p (zeroProjection s q (2*n)) A - ringExpect p A‖^6 ≤
      (4 * ringSixthCost p R (2*(4*B)) / c) / ((2*n:ℕ):ℝ) :=
  (zeroProjection_isSector s q p (2*n)).local_bound (flip_sector s q _) hc hp ha hb

end Hubbard.Sector
