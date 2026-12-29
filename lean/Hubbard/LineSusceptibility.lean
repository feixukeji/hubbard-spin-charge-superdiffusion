module

public import Hubbard.LineDecay
public import Hubbard.LineCurrentOrbit
import Mathlib.Tactic.NoncommRing

/-!
# Strictly positive susceptibility for the infinite chain

A local KMS test avoids the use of any path-space or loop assumption.
For a local operator A, the centred observable
A* αᵢᵦ(A) - A A* pairs with B as ω([A,B] A*).
Subtracting the tests for an up-spin annihilator and creator gives exactly
one half against the density on its own site, and zero on every other site.
Both tests are exponentially localized. Cauchy--Schwarz for spatial sums
therefore proves strict positivity at zero momentum.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped ComplexOrder
namespace Hubbard.Line

attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Model) (q : Channel) {X : Family}

def susceptibility : ℝ := (momentumPair p 0 (densityOp q 0) (densityOp q 0)).re

theorem susceptibility_norm_sq :
    susceptibility p q = ‖vector p 0 (local_mem_span p (densityAt_local q 0))‖ ^ 2 :=
  (norm_sq_vector p 0 _).symm

theorem susceptibility_sum :
    HasSum (fun x : ℤ => (chainCov p (densityOp q 0) (densityOp q x)).re)
      (susceptibility p q) := by
  have hd : densityOp q 0 ∈ lineSpan p := local_mem_span p (densityAt_local q 0)
  have hs := summable_pairAt p hd hd
  have h : HasSum (fun x => (pairAt p (densityOp q 0) (densityOp q 0) x).re)
      (∑' x, pairAt p (densityOp q 0) (densityOp q 0) x).re :=
    Complex.reCLM.hasSum hs.hasSum
  simpa only [susceptibility, momentumPair, phase_zero_left, one_mul, pairAt,
    star_densityOp, translate_densityOp, zero_add] using h

def kmsTest (hx : Local X) : ChainAlg :=
  star (ofQuasi hx.quasi) * localOrbit p hx (p.β * Complex.I) -
    ofQuasi hx.quasi * star (ofQuasi hx.quasi)

theorem expLocal_kmsTest (hx : Local X) : ExpLocal p (kmsTest p hx) :=
  ((hx.expLocal p).adjoint.mul (hx.expLocal_orbit p _)).sub
    ((hx.expLocal p).mul (hx.expLocal p).adjoint)

theorem kmsTest_eval (hx : Local X) (b : ChainAlg) :
    state p (b * kmsTest p hx) = state p (⁅ofQuasi hx.quasi,b⁆ * star (ofQuasi hx.quasi)) := by
  have he : localOrbit p hx (p.β * Complex.I) =
      ofQuasi (hx.act_quasi p (-(p.β:ℂ))) := by
    unfold localOrbit expOrbit
    rw [mul_left_comm, Complex.I_mul_I, mul_neg_one]
  rw [kmsTest, mul_sub, map_sub, ← mul_assoc, he, ← state_kms_local p hx,
    Ring.lie_def, sub_mul, map_sub, mul_assoc, mul_assoc]

theorem state_kmsTest (hx : Local X) : state p (kmsTest p hx) = 0 := by
  simpa only [one_mul, Ring.lie_def, mul_one, sub_self, zero_mul, map_zero] using
    kmsTest_eval p hx 1

theorem chainCov_kmsTest (hx : Local X) (b : ChainAlg) :
    chainCov p b (kmsTest p hx) = state p (⁅ofQuasi hx.quasi,b⁆ * star (ofQuasi hx.quasi)) := by
  rw [chainCov, state_kmsTest, mul_zero, sub_zero, kmsTest_eval]

/-- A probe for a single longitudinal charge, in either channel. -/
def densityProbe : ChainAlg :=
  kmsTest p (local_destroy 0 .up) - kmsTest p (local_destroy 0 .up).adjoint

theorem densityProbe_expLocal : ExpLocal p (densityProbe p) :=
  (expLocal_kmsTest p _).sub (expLocal_kmsTest p _)

theorem density_annihilate (x : ℤ) :
    ⁅annihilate 0 .up, densityOp q x⁆ =
      if x = 0 then (1/2 : ℂ) • annihilate 0 .up else 0 := by
  have h₁ : ⁅(1 : ChainAlg), annihilate 0 .up⁆ = 0 := by simp [Ring.lie_def]
  rw [← lie_skew, densityOp_eq]
  cases q <;> by_cases hx : x = 0 <;>
    simp [density, charge, spinZ, smul_lie, sub_lie, add_lie,
      car_line.num_annihilate, hx, h₁]

theorem density_create (x : ℤ) :
    ⁅star (annihilate 0 .up), densityOp q x⁆ =
      if x = 0 then -((1/2 : ℂ) • star (annihilate 0 .up)) else 0 := by
  have h₁ : ⁅(1 : ChainAlg), star (annihilate 0 .up)⁆ = 0 := by simp [Ring.lie_def]
  rw [← lie_skew, densityOp_eq]
  cases q <;> by_cases hx : x = 0 <;>
    simp [density, charge, spinZ, smul_lie, sub_lie, add_lie,
      car_line.num_create, hx, h₁]

theorem densityProbe_eval (x : ℤ) :
    chainCov p (densityOp q x) (densityProbe p) = if x = 0 then (1/2:ℂ) else 0 := by
  have hsub (a b c : ChainAlg) : chainCov p a (b-c) = chainCov p a b - chainCov p a c := by
    simp only [chainCov, mul_sub, map_sub]
    ring
  rw [densityProbe, hsub, chainCov_kmsTest, chainCov_kmsTest, ofQuasi_star (local_destroy 0 .up).quasi,
    show ofQuasi (local_destroy 0 .up).quasi = annihilate 0 .up from rfl,
    star_star, density_annihilate, density_create]
  split
  · rw [neg_mul, map_neg, sub_neg_eq_add, ← map_add, smul_mul_assoc, smul_mul_assoc, ← smul_add,
      show annihilate 0 .up * star (annihilate 0 .up) + star (annihilate 0 .up) * annihilate 0 .up = 1
        from car_line.diag _ _, map_smul, state_one, smul_eq_mul, mul_one]
  · simp

theorem densityProbe_pair (x : ℤ) :
    pairAt p (densityOp q 0) (densityProbe p) x = if x = 0 then (1/2:ℂ) else 0 := by
  have h := chainCov_translate_pair p (densityOp q 0) (densityProbe p) (-x) 0
  rw [translate_densityOp, zero_add, translate_zero, zero_sub, neg_neg] at h
  rw [pairAt, star_densityOp, ← h]
  change chainCov p (densityOp q (-x)) (densityProbe p) = _
  simp only [densityProbe_eval, neg_eq_zero]

theorem densityProbe_overlap :
    (∑' x : ℤ, pairAt p (densityOp q 0) (densityProbe p) x) = (1/2:ℂ) := by
  rw [tsum_eq_single (0:ℤ) (fun x hx => by rw [densityProbe_pair, ite_eq_right hx]),
    densityProbe_pair, ite_eq_left rfl]

/-- A quantitative lower bound expressed using the finite probe variance. -/
theorem susceptibility_lower :
    (1/4:ℝ) ≤ susceptibility p q * ‖∑' x : ℤ, pairAt p (densityProbe p) (densityProbe p) x‖ := by
  have hd : ExpLocal p (densityOp q 0) := (densityAt_local q 0).expLocal p
  have hz := densityProbe_expLocal p
  have h := norm_sum_chainCov_sq_le p (hd.summable hz) (hd.summable hd) (hz.summable hz)
  change ‖∑' x, pairAt p (densityOp q 0) (densityProbe p) x‖ ^ 2 ≤
    ‖∑' x, pairAt p (densityOp q 0) (densityOp q 0) x‖ *
      ‖∑' x, pairAt p (densityProbe p) (densityProbe p) x‖ at h
  have hnn := chainCov_sum_nonneg p (hd.summable hd)
  change 0 ≤ ∑' x, pairAt p (densityOp q 0) (densityOp q 0) x at hnn
  have he : susceptibility p q = ‖∑' x, pairAt p (densityOp q 0) (densityOp q 0) x‖ := by
    simp only [susceptibility, momentumPair, phase_zero_left, one_mul]
    rw [← Complex.ofReal_re ‖∑' x, pairAt p (densityOp q 0) (densityOp q 0) x‖,
      Complex.norm_of_nonneg' hnn]
  rw [he]
  rw [densityProbe_overlap, norm_div, norm_one, Complex.norm_ofNat] at h
  norm_num at h
  exact h

theorem susceptibility_pos : 0 < susceptibility p q := by
  by_contra! h
  have h' := mul_nonpos_of_nonpos_of_nonneg h
    (norm_nonneg (∑' x : ℤ, pairAt p (densityProbe p) (densityProbe p) x))
  linarith [susceptibility_lower p q]

/-- Static susceptibility for a density measured in units a. -/
def thermalSusceptibility (a : ℝ) : ℝ := p.β * a^2 * susceptibility p q

theorem thermalSusceptibility_pos (hβ : 0 < p.β) {a : ℝ} (ha : a ≠ 0) :
    0 < thermalSusceptibility p q a :=
  mul_pos (mul_pos hβ (sq_pos_of_ne_zero ha)) (susceptibility_pos p q)

end Hubbard.Line
