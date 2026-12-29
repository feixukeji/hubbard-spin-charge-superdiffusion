module

public import Hubbard.Shiba
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Tactic.NoncommRing

/-!
# Longitudinal continuity and polarisation (Sections 2, 3 and 6)

The argument uses a finite set of oriented edges. Arbitrary site weights
give continuity at one site, total conservation and the open-chain
polarisation identity as three special cases of a single commutator.
-/

@[expose] public section
noncomputable section
namespace Hubbard
open Spin

attribute [local instance 100] LieRing.ofAssociativeRing

inductive Channel where
  | spin | charge

variable {ι A : Type*} [Ring A]

private lemma comm_mul (u v w : A) : ⁅u, v * w⁆ = ⁅u, v⁆ * w + v * ⁅u, w⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

private lemma comm_one (u : A) : ⁅u, (1 : A)⁆ = 0 := by simp [Ring.lie_def]

private lemma one_comm (u : A) : ⁅(1 : A), u⁆ = 0 := by simp [Ring.lie_def]

private lemma comm_odd (u v w : A) : ⁅u * v, w⁆ = u * anti v w - anti w u * v := by
  simp only [Ring.lie_def, anti]
  noncomm_ring

variable [StarRing A] {c : ι → Spin → A}

namespace CAR

lemma num_create [DecidableEq ι] (h : CAR c) (z : ι) (r : Spin) (x : ι) (s : Spin) :
    ⁅num c z r, star (c x s)⁆ = if z = x ∧ r = s then star (c x s) else 0 := by
  unfold num hop
  rw [comm_odd, h.cc]
  split
  · next he =>
      obtain ⟨rfl, rfl⟩ := he
      rw [h.diag, mul_one, zero_mul, sub_zero]
  · next he =>
      rw [h.off z r x s (not_and_or.mp he), mul_zero, zero_mul, sub_zero]

lemma num_annihilate [DecidableEq ι] (h : CAR c) (z : ι) (r : Spin) (x : ι) (s : Spin) :
    ⁅num c z r, c x s⁆ = if z = x ∧ r = s then -c x s else 0 := by
  unfold num hop
  rw [comm_odd, h.aa]
  split
  · next he =>
      obtain ⟨rfl, rfl⟩ := he
      rw [h.diag, one_mul, mul_zero, zero_sub]
  · next he =>
      rw [h.off x s z r ((not_and_or.mp he).imp Ne.symm Ne.symm), mul_zero, zero_mul, sub_zero]

lemma num_hop [DecidableEq ι] (h : CAR c) (z : ι) (r : Spin) (x y : ι) (s : Spin) :
    ⁅num c z r, hop c x y s⁆ =
      (if z = x ∧ r = s then hop c x y s else 0) -
      (if z = y ∧ r = s then hop c x y s else 0) := by
  unfold hop
  rw [comm_mul, h.num_create, h.num_annihilate]
  split_ifs <;> simp

end CAR

variable [Algebra ℂ A]

def density (c : ι → Spin → A) : Channel → ι → A
  | .spin => spinZ c
  | .charge => charge c

def current (c : ι → Spin → A) : Channel → ι → ι → A
  | .spin => spinCurrent c
  | .charge => chargeCurrent c

def weight : Channel → Spin → ℂ
  | .spin, down => -(1/2)
  | _, _ => 1/2

variable [Fintype ι]

def polar (c : ι → Spin → A) (q : Channel) (f : ι → ℂ) : A :=
  ∑ z, f z • density c q z

namespace CAR

theorem polar_hop (h : CAR c) (q : Channel) (f : ι → ℂ) (x y : ι) (s : Spin) :
    ⁅polar c q f, hop c x y s⁆ = ((f x - f y) * weight q s) • hop c x y s := by
  classical
  have hd (z : ι) :
      ⁅density c q z, hop c x y s⁆ = weight q s •
        ((if z = x then hop c x y s else 0) - (if z = y then hop c x y s else 0)) := by
    cases q <;> cases s <;>
      simp [density, spinZ, charge, weight, smul_lie, sub_lie, add_lie, one_comm, h.num_hop]
    module
  rw [polar, sum_lie]
  simp_rw [smul_lie, hd, smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib]
  rw [Fintype.sum_ite_eq', Fintype.sum_ite_eq']
  module

/-- The contact term on a single bond, with the charge normalisation of (1.1). -/
theorem polar_current (h : CAR c) (q : Channel) (f : ι → ℂ) (x y : ι) :
    ⁅polar c q f, current c q x y⁆ = (Complex.I * (f y - f x) / 4) • bond c x y := by
  cases q <;>
    simp only [current, spinCurrent, chargeCurrent, flux, lie_add, lie_sub,
      lie_smul, h.polar_hop, weight, bond] <;> module

lemma polar_bond (h : CAR c) (q : Channel) (f : ι → ℂ) (x y : ι) :
    Complex.I • ⁅polar c q f, bond c x y⁆ = (f y - f x) • current c q x y := by
  cases q <;>
    simp only [bond, lie_add, h.polar_hop, weight, current, spinCurrent,
      chargeCurrent, flux] <;> module

/-- The kinetic term is the only contribution, for arbitrary values of all
three parameters. The orientation of an edge fixes the current's sign. -/
theorem polar_derivative (h : CAR c) (q : Channel) (f : ι → ℂ)
    (bonds : Finset (ι × ι)) (U μ H : ℝ) :
    Complex.I • ⁅hamiltonian c Finset.univ bonds U μ H, polar c q f⁆ =
      ∑ e ∈ bonds, (f e.2 - f e.1) • current c q e.1 e.2 := by
  have hn (z : ι) (s : Spin) : ⁅polar c q f, num c z s⁆ = 0 := by
    rw [num, h.polar_hop, sub_self, zero_mul, zero_smul]
  rw [← lie_skew]
  simp only [hamiltonian, lie_sub, lie_add, lie_smul, lie_neg, lie_sum,
    interaction, comm_mul, spinZ, charge, hn, comm_one, sub_zero, smul_zero,
    zero_mul, mul_zero, Finset.sum_const_zero, add_zero, neg_neg, Finset.smul_sum,
    h.polar_bond]

/-- Local continuity in either channel, including the ends of an open graph. -/
theorem continuity [DecidableEq ι] (h : CAR c) (q : Channel) (z : ι)
    (bonds : Finset (ι × ι)) (U μ H : ℝ) :
    Complex.I • ⁅hamiltonian c Finset.univ bonds U μ H, density c q z⁆ =
      ∑ e ∈ bonds, ((if e.2 = z then current c q e.1 e.2 else 0) -
                   (if e.1 = z then current c q e.1 e.2 else 0)) := by
  simpa [polar, sub_smul, ite_smul] using
    h.polar_derivative q (fun x => if x = z then 1 else 0) bonds U μ H

theorem total_conservation (h : CAR c) (q : Channel) (bonds : Finset (ι × ι)) (U μ H : ℝ) :
    Complex.I • ⁅hamiltonian c Finset.univ bonds U μ H, ∑ z, density c q z⁆ = 0 := by
  simpa [polar] using h.polar_derivative q (fun _ => 1) bonds U μ H

end CAR
end Hubbard
