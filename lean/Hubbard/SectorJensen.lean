module

public import Hubbard.FiniteOrbit
public import Hubbard.TraceBound
public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal

/-!
# Sixth moments under a finite Gibbs sector projection

The projection commutes with the Hamiltonian. The measured operator may
connect different sectors. Trace cyclicity permits compression of each
positive test at both ends. Three applications of Cauchy--Schwarz in
the compressed state give the sixth moment estimate.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator
namespace Hubbard.Sector
open Thermal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K P X : Matrix ι ι ℂ} {β : ℝ}

structure Projection (K P : Matrix ι ι ℂ) : Prop where
  self : star P = P
  sq : P * P = P
  commute : Commute K P

theorem Projection.compl (h : Projection K P) : Projection K (1-P) := by
  refine ⟨by rw [star_sub,star_one,h.self], ?_, (Commute.one_right _).sub_right h.commute⟩
  rw [mul_sub, mul_one, sub_mul, one_mul, h.sq, sub_self, sub_zero]

theorem Projection.commute_weight (h : Projection K P) (β : ℝ) :
    Commute (boltzmann β K) P := (h.commute.smul_left (-(β:ℂ))).exp_left

/-- The usual normalized expectation in a Gibbs sector. -/
def expect (β : ℝ) (K P X : Matrix ι ι ℂ) := gibbs β K (P*X) / gibbs β K P

theorem Projection.compress (h : Projection K P) (β : ℝ) (X : Matrix ι ι ℂ) :
    gibbs β K (P * X * P) = gibbs β K (P * X) := by
  rw [gibbs, gibbs, ← mul_assoc, Matrix.trace_mul_comm _ P,
    ← mul_assoc, ← (h.commute_weight β).eq, mul_assoc, ← mul_assoc P P, h.sq]

theorem div_nn {a b : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Complex.eq_coe_norm_of_nonneg ha, Complex.eq_coe_norm_of_nonneg hb,
    ← Complex.ofReal_div, Complex.nonneg_iff, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by positivity,rfl⟩

theorem gibbs_nonneg (hK : star K = K) (β : ℝ) (hX : 0 ≤ X) :
    0 ≤ gibbs β K X := by
  have hp := (boltzmann_posDef hK β).posSemidef
  exact div_nn (trace_mul_nonneg_of_posSemidef hp (Matrix.nonneg_iff_posSemidef.mp hX))
    hp.trace_nonneg

theorem Projection.nonneg (h : Projection K P) (hK : star K = K) (β : ℝ) (hX : 0 ≤ X) :
    0 ≤ gibbs β K (P * X) := by
  rw [← h.compress]
  apply gibbs_nonneg hK
  have hp := (Matrix.nonneg_iff_posSemidef.mp hX).conjTranspose_mul_mul_same P
  rw [← Matrix.star_eq_conjTranspose,h.self] at hp
  exact hp.nonneg

theorem Projection.prob_nonneg (h : Projection K P) (hK : star K = K) (β : ℝ) :
    0 ≤ gibbs β K P := by
  simpa only [mul_one] using h.nonneg hK β (zero_le_one : (0 : Matrix ι ι ℂ) ≤ 1)

theorem Projection.le (h : Projection K P) (hK : star K = K) (β : ℝ) (hX : 0 ≤ X) :
    gibbs β K (P * X) ≤ gibbs β K X := by
  have hp := h.compl.nonneg hK β hX
  rw [sub_mul, one_mul, gibbs, mul_sub, Matrix.trace_sub, sub_div, sub_nonneg] at hp
  exact hp

def functional (h : Projection K P) (hK : star K = K) (β : ℝ) :
    Matrix ι ι ℂ →ₚ[ℂ] ℂ := PositiveLinearMap.mk₀
  { toFun := expect β K P
    map_add' := fun x y => by
      simp only [expect, gibbs, mul_add, Matrix.trace_add, add_div]
    map_smul' := fun z x => by
      simp only [expect, gibbs, mul_smul_comm, Matrix.trace_smul, RingHom.id_apply,
        smul_eq_mul, mul_div_assoc] }
  (fun _ hx => div_nn (h.nonneg hK β hx) (h.prob_nonneg hK β))

theorem expect_one (hp : 0 < (gibbs β K P).re) : expect β K P 1 = 1 := by
  rw [expect, mul_one, div_self]
  exact fun e => by rw [e, Complex.zero_re] at hp; exact lt_irrefl _ hp

/-- Jensen for sixth powers of a self-adjoint matrix in any state. -/
theorem sixth_jensen (f : Matrix ι ι ℂ →ₚ[ℂ] ℂ) (hf : f 1 = 1) (hX : star X = X) :
    ‖f X‖^6 ≤ ‖f (X^6)‖ := by
  have h₂ : ‖f X‖^2 ≤ ‖f (X^2)‖ := by
    simpa only [star_one,one_mul,hf,norm_one,hX,sq] using
      PositiveLinearMap.norm_map_star_mul_sq_le f 1 X
  have h₄ : ‖f (X^2)‖^2 ≤ ‖f (X^4)‖ := by
    have h := PositiveLinearMap.norm_map_star_mul_sq_le f 1 (X^2)
    rw [star_one,one_mul,one_mul,hf,norm_one,one_mul,star_pow,hX,← pow_add] at h
    exact h
  have h₆ : ‖f (X^4)‖^2 ≤ ‖f (X^2)‖ * ‖f (X^6)‖ := by
    have h := PositiveLinearMap.norm_map_star_mul_sq_le f X (X^3)
    rw [hX,star_pow,hX,← pow_add,← pow_succ',← sq X] at h
    exact h
  rw [show (6:ℕ) = 2*3 by decide, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h₂ 3).trans ?_
  rcases (norm_nonneg (f (X^2))).eq_or_lt with hz | hp
  · rw [← hz,zero_pow (by decide : 3 ≠ 0)]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ hp
  rw [← pow_succ', show (3+1:ℕ) = 2*2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h₄ 2).trans h₆

theorem Projection.sixth (h : Projection K P) (hK : star K = K)
    (hp : 0 < (gibbs β K P).re) (hX : star X = X) :
    ‖expect β K P X‖^6 ≤ (gibbs β K (X^6)).re / (gibbs β K P).re := by
  have hx : 0 ≤ X^6 := by
    have h₆ := star_mul_self_nonneg (X^3)
    rw [star_pow,hX,← pow_add] at h₆
    exact h₆
  have hi := h.nonneg hK β hx
  have hb := h.prob_nonneg hK β
  have he : ‖expect β K P X‖^6 ≤ ‖expect β K P (X^6)‖ :=
    sixth_jensen (functional h hK β) (expect_one hp) hX
  refine he.trans ?_
  have hnorm {z : ℂ} (hz : 0 ≤ z) : ‖z‖ = z.re := by
    rw [← Complex.ofReal_re ‖z‖, Complex.norm_of_nonneg' hz]
  rw [expect, norm_div, hnorm hi, hnorm hb]
  exact div_le_div_of_nonneg_right (Complex.le_def.mp (h.le hK β hx)).1 hp.le

end Hubbard.Sector
