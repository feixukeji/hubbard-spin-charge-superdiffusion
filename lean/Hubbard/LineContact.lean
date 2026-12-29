module

public import Hubbard.LineContactBulk
public import Hubbard.LineDuhamelLimit
public import Hubbard.LineContinuity

/-!
# The zero-time Duhamel contact identity

The step polarisation across a single bond differentiates to its current.
Its commutator with the current at the origin vanishes unless the two bonds
coincide. This identity holds before taking the box limit, so the spatial
sum of the limiting Duhamel products at time zero has just one term.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock
attribute [local instance 100] LieRing.ofAssociativeRing

variable (p : Model) (q : Channel) (hβ : 0 < p.β)

include hβ in
theorem boxDuhamel_contact (x : ℤ) {n : ℕ} (hn : x.natAbs + 1 ≤ n) :
    (p.β : ℂ) * boxDuhamel p (currentAt q x) (currentAt q 0) 0 n =
      if x = 0 then (1/4 : ℂ) * finite p (bondAt 0) n else 0 := by
  have hx : x ∈ box n := by rw [mem_box]; omega
  have hy : x+1 ∈ box n := by rw [mem_box]; omega
  have hjump :
      (if (site n x).val < (site n (0+1)).val then (1:ℂ) else 0) -
      (if (site n x).val < (site n 0).val then (1:ℂ) else 0) =
      if x = 0 then 1 else 0 := by
    have ha := pos_site hx
    have hb := pos_site (zero_mem_box n)
    have hc := pos_site (n := n) (i := 0+1) (mem_box.mpr (by omega))
    unfold pos at ha hb hc
    split_ifs <;> first | omega | simp
  simp only [boxDuhamel, Thermal.evolve_zero, currentAt]
  rw [← bond_as_derivative p q (site_succ x hx hy), Thermal.duhamel_derivative hβ.ne',
    (car_chain _).polar_current, hjump]
  by_cases h : x = 0
  · rw [ite_eq_left h, ite_eq_left h, mul_one, finite, expect, H_full]
    simp only [bondAt, Thermal.gibbs, mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]
    rw [← mul_assoc, ← mul_div_assoc (-Complex.I) Complex.I, neg_mul, Complex.I_mul_I, neg_neg]
  · simp [h, Thermal.gibbs]

include hβ in
theorem currentDuhamel_contact_at (x : ℤ) :
    p.β * stripAverage p.β (currentCorrC p q x) 0 =
      if x = 0 then (state p (bond annihilate 0 1)).re / 4 else 0 := by
  have hb := (bondAt_local 0).tendsto p
  rw [omega_bondAt] at hb
  have ht : Tendsto (fun n => if x = 0 then (finite p (bondAt 0) n).re / 4 else 0)
      atTop (𝓝 (if x = 0 then (state p (bond annihilate 0 1)).re / 4 else 0)) := by
    by_cases h : x = 0
    · simp only [h, ite_true]
      exact (Complex.continuous_re.continuousAt.tendsto.comp hb).div_const _
    · simp only [h, ite_false]
      exact tendsto_const_nhds
  refine tendsto_nhds_unique ((currentDuhamel_limit p q hβ x 0).const_mul p.β) (ht.congr' ?_)
  filter_upwards [eventually_ge_atTop (x.natAbs+1)] with n hn
  have h := congrArg Complex.re (boxDuhamel_contact p q hβ x hn)
  rw [Complex.re_ofReal_mul, apply_ite Complex.re, Complex.zero_re,
    show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    one_div, inv_mul_eq_div] at h
  exact h.symm

include hβ in
/-- The contact term equals the zero-momentum Duhamel product at time zero. -/
theorem totalDuhamel_contact :
    p.β * totalDuhamel p q 0 = (state p (bond annihilate 0 1)).re / 4 := by
  have h : HasSum (fun x : ℤ => if x = 0 then (state p (bond annihilate 0 1)).re / 4 else 0)
      ((state p (bond annihilate 0 1)).re / 4) := by
    simpa using hasSum_ite_eq (0:ℤ) ((state p (bond annihilate 0 1)).re / 4)
  exact ((hasSum_currentDuhamel p q hβ 0).mul_left p.β).unique
    (h.congr_fun (currentDuhamel_contact_at p q hβ))

end Hubbard.Line
