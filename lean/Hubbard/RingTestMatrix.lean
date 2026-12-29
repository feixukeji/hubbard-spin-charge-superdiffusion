module

public import Hubbard.LineRingWindow

/-!
# Stationarity and testing in the periodic Gibbs state

The generator is the matrix commutator i[H,·] for the physical periodic
Hamiltonian. Both the current trajectory and its integrated value are
matrix functions. The weighted Cauchy–Schwarz estimate uses exactly the
normalized trace of that same ring.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line.RingTest
open RingWindow Thermal

variable (p : Model) (q : Channel) {L n : ℕ}

def derivative (A : Chain.Space L) := Complex.I • (ringH p L * A - A * ringH p L)

def derivativeL (L : ℕ) : Chain.Space L →L[ℝ] Chain.Space L :=
  LinearMap.toContinuousLinearMap
    { toFun := derivative p
      map_add' := by
        intro A B
        simp only [derivative,mul_add,add_mul,add_sub_add_comm,smul_add]
      map_smul' := by
        intro c A
        simp only [derivative,mul_smul_comm,smul_mul_assoc,← smul_sub,RingHom.id_apply]
        exact smul_comm _ _ _ }

def pairing (A : Chain.Space L) : Chain.Space L →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ringExpect p (star X * A)
      map_add' := by
        intro X Y
        simp only [ringExpect,gibbs,star_add,add_mul,mul_add,Matrix.trace_add,add_div]
      map_smul' := by
        intro c X
        simp only [ringExpect,gibbs,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,
          Matrix.trace_smul,smul_div_assoc,RingHom.id_apply] }

theorem pairing_eq (A X : Chain.Space L) :
    pairing p A X = ringExpect p (star X * A) := rfl

theorem derivative_star (X : Chain.Space L) :
    star (derivative p X) = derivative p (star X) := by
  rw [derivative,star_smul,star_sub,star_mul,star_mul,ring_self,Complex.star_def,
    Complex.conj_I,neg_smul,← smul_neg,neg_sub]
  rfl

theorem derivative_product (X A : Chain.Space L) :
    derivative p (X*A) = derivative p X * A + X * derivative p A := by
  simp only [derivative,smul_mul_assoc,mul_smul_comm,← smul_add,sub_mul,mul_sub,mul_assoc,
    sub_add_sub_cancel]

theorem stationary (X A : Chain.Space L) :
    pairing p A (derivative p X) = -pairing p (derivative p A) X := by
  have h : ringExpect p (derivative p (star X * A)) = 0 :=
    gibbs_commutator p.β (ringH p L) (star X * A)
  rw [derivative_product,ringExpect,gibbs,mul_add,Matrix.trace_add,add_div] at h
  rw [pairing_eq,pairing_eq,derivative_star]
  exact eq_neg_of_add_eq_zero_left h

theorem orbit_deriv (X : Chain.Space L) (u : ℝ) :
    HasDerivAt (fun s => evolve s (ringH p L) X)
      (derivative p (evolve u (ringH p L) X)) u := by
  let H := ringH p L
  have h := ((hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • H) u).mul_const X).mul
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Complex.I • H) u)
  simp_rw [← evolveR_eq_evolve]
  refine h.congr_deriv ?_
  simp only [derivative,evolveR,H,neg_smul,mul_neg,smul_mul_assoc,mul_smul_comm,mul_assoc,
    smul_add,smul_neg,sub_eq_add_neg]

theorem continuous_evolve (X : Chain.Space L) :
    Continuous (fun s => evolve s (ringH p L) X) :=
  continuous_iff_continuousAt.mpr (fun t => (orbit_deriv p X t).continuousAt)

theorem derivative_integrated (n : ℕ) (s : ℝ) :
    derivative p (integratedTotal p q n s) =
      evolve s (ringH p (2*n)) (total q n) - total q n := by
  let f := fun t => evolve t (ringH p (2*n)) (total q n)
  have hc : Continuous f := continuous_evolve p (total q n)
  have hd : Continuous (fun t => derivativeL p (2*n) (f t)) :=
    (derivativeL p (2*n)).continuous.comp hc
  change derivativeL p (2*n) (∫ t in (0:ℝ)..s, f t) = _
  rw [← (derivativeL p (2*n)).intervalIntegral_comp_comm (hc.intervalIntegrable 0 s)]
  change (∫ t in (0:ℝ)..s, derivative p (evolve t (ringH p (2*n)) (total q n))) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := f) (fun t _ => orbit_deriv p (total q n) t) (hd.intervalIntegrable 0 s)]
  simp only [f,evolve_zero]

theorem drift (A : Chain.Space (2*n)) (s : ℝ) :
    pairing p A (evolve s (ringH p (2*n)) (total q n)) - ringExpect p (total q n * A) =
      -pairing p (derivative p A) (integratedTotal p q n s) := by
  have h := stationary p (integratedTotal p q n s) A
  rw [derivative_integrated,map_sub,pairing_eq p A (total q n),total_self] at h
  exact h

theorem space_complex (a b : Space p n) :
    inner ℂ a b = partition p.β (ringH p (2*n)) *
      pairing p (read p n b) (read p n a) := by
  rw [space_inner,pairing_eq,ringExpect,gibbs,
    mul_div_cancel₀ _ (partition_ne_zero (ring_self p _) _)]
  rfl

theorem cauchy (X A : Chain.Space (2*n)) :
    ‖pairing p A X‖ ≤ ringNorm p X * ringNorm p A := by
  let a := (read p n).symm X
  let b := (read p n).symm A
  have h := norm_inner_le_norm (𝕜 := ℂ) a b
  have hp := partitionRe_pos p n
  have he : ‖partition p.β (ringH p (2*n))‖ = partitionRe p n := by
    have ht : (partitionRe p n : ℂ) = partition p.β (ringH p (2*n)) := by
      apply Complex.ext
      · rfl
      · rw [Complex.ofReal_im,partition_real (ring_self p _) _]
    rw [← ht,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  have ha : read p n a = X := LinearEquiv.apply_symm_apply _ _
  have hb : read p n b = A := LinearEquiv.apply_symm_apply _ _
  rw [space_complex,norm_mul,he,ha,hb] at h
  have hg : ‖a‖ * ‖b‖ = partitionRe p n * (ringNorm p X * ringNorm p A) := by
    apply (sq_eq_sq₀ (by positivity) (by unfold ringNorm; positivity)).mp
    rw [mul_pow,space_norm,space_norm,ha,hb]
    ring
  rw [hg] at h
  exact le_of_mul_le_mul_left h hp

theorem drift_bound (A : Chain.Space (2*n)) (s : ℝ) :
    ‖pairing p A (evolve s (ringH p (2*n)) (total q n)) - ringExpect p (total q n * A)‖ ≤
      ringNorm p (integratedTotal p q n s) * ringNorm p (derivative p A) := by
  rw [drift,norm_neg]
  exact cauchy p _ _

end Hubbard.Line.RingTest
