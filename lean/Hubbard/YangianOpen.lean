module

public import Hubbard.YangianDY
public import Hubbard.LineContinuity

/-!
# Weighted Yangian charge on a physical open chain

Each interior contribution is expressed by one forward difference of
the radial weight. The constant weight therefore leaves only the
endpoint spins. The Gibbs overlap follows by stationarity.
-/

@[expose] public section
noncomputable section

namespace Hubbard.Yangian

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] {L : ℕ}
  {c : Fin L → Spin → A} {a b : Fin L}

/-- A coefficient for ordered pairs, zero on and below the diagonal. -/
def radial (w : ℕ → ℂ) (i k : Fin L) :=
  if i.val < k.val then w (k.val - i.val) else 0

def weightDiff (w : ℕ → ℂ) (r : ℕ) := w r - w (r+1)

/-- Outside the current bond the displacement on the right is measured
from b = a+1 and on the left from a. -/
def tail (c : Fin L → Spin → A) (w : ℕ → ℂ) (a b z : Fin L) :=
  if b.val < z.val then weightDiff w (z.val-b.val) • JS3 c a b z
  else if z.val < a.val then weightDiff w (a.val-z.val) • JS3 c a b z else 0

theorem edgeTerm_eq (h : CAR c) (hab : a.val+1 = b.val) (w : ℕ → ℂ) (z : Fin L) :
    edgeTerm c (radial w) a b z =
      (if z = a then w 1 • cross (S c a) (J c a b) else 0) -
      (if z = b then w 1 • JS3 c a b b else 0) + tail c w a b z := by
  have hn : a ≠ b := by omega
  by_cases ha : z = a
  · subst z
    simp [edgeTerm, radial, tail, hn, show ¬ b.val < a.val by omega,
      show a.val < b.val by omega, show b.val-a.val = 1 by omega]
  by_cases hb : z = b
  · subst z
    simp [edgeTerm, radial, tail, hn.symm, show ¬ b.val < a.val by omega,
      show a.val < b.val by omega, show b.val-a.val = 1 by omega]
  rw [edgeTerm, S_cross_J h (Ne.symm ha) (Ne.symm hb), ite_eq_right ha, ite_eq_right hb,
    sub_zero, zero_add]
  rcases lt_or_ge z.val a.val with hl | hr
  · simp only [radial, tail, hl, show ¬ a.val < z.val by omega, show z.val < b.val by omega,
      show ¬ b.val < z.val by omega, ite_true, ite_false, sub_self, zero_smul, zero_add,
      weightDiff, show b.val-z.val = a.val-z.val+1 by omega]
    rw [smul_neg, ← neg_smul, neg_sub]
  · simp only [radial, tail, show ¬ z.val < a.val by omega, show a.val < z.val by omega,
      show ¬ z.val < b.val by omega, show b.val < z.val by omega, ite_true, ite_false,
      sub_self, zero_smul, add_zero, weightDiff, show z.val-a.val = z.val-b.val+1 by omega]

theorem sum_edgeTerm (h : CAR c) (hab : a.val+1 = b.val) (w : ℕ → ℂ) :
    (∑ z, edgeTerm c (radial w) a b z) =
      w 1 • A3 c a b + ∑ z, tail c w a b z := by
  simp_rw [edgeTerm_eq h hab, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Fintype.sum_ite_eq']
  rw [A3, smul_sub, JS3]

/-- The finite-range charge with the current counterterm of equation (yang). -/
def Y (c : Fin L → Spin → A) (w : ℕ → ℂ) (U : ℝ) :=
  bilocal c (radial w) +
    (w 1 / (U:ℂ)) • ∑ e ∈ Chain.openBonds L, spinCurrent c e.1 e.2

/-- Finite open-chain equation (dy). The complete boundary correction
is displayed separately from the sum of weight differences. -/
theorem dy_open {c : Fin (L+1) → Spin → A} (h : CAR c) (w : ℕ → ℂ) {U : ℝ}
    (hU : U ≠ 0) (μ : ℝ) :
    Complex.I • ⁅hamiltonian c Finset.univ (Chain.openBonds (L+1)) U μ 0, Y c w U⁆ =
      (∑ e ∈ Chain.openBonds (L+1), ∑ z, tail c w e.1 e.2 z) +
      (2 * w 1 / (U:ℂ)) • (spinZ c 0 - spinZ c (Fin.last L)) := by
  have hu := Complex.ofReal_ne_zero.mpr hU
  rw [Y, lie_add, lie_smul, smul_add, d_bilocal h, smul_comm Complex.I (w 1 / (U:ℂ)),
    dj_open h, smul_sub, smul_smul, smul_smul, div_mul_cancel₀ _ hu]
  have hadj (e) (he : e ∈ Chain.openBonds (L+1)) : e.1.val + 1 = e.2.val :=
    (Finset.mem_filter.mp he).2
  rw [Finset.sum_congr rfl (fun e he => sum_edgeTerm h (hadj e he) w),
    Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [show w 1 / (U:ℂ) * 2 = 2 * w 1 / (U:ℂ) by ring]
  abel

theorem dy_uncut {c : Fin (L+1) → Spin → A} (h : CAR c) {U : ℝ}
    (hU : U ≠ 0) (μ : ℝ) :
    Complex.I • ⁅hamiltonian c Finset.univ (Chain.openBonds (L+1)) U μ 0,
        Y c (fun _ => 1) U⁆ =
      (2 / (U:ℂ)) • (spinZ c 0 - spinZ c (Fin.last L)) := by
  rw [dy_open h _ hU]
  simp [tail, weightDiff]

open Fock

/-- The longitudinal charge on the actual Fock space. -/
def openY (L : ℕ) (w : ℕ → ℂ) (U : ℝ) : Chain.Space L := Y annihilator w U

theorem openY_derivative (L : ℕ) {U : ℝ} (hU : U ≠ 0) (μ : ℝ) :
    Complex.I • ⁅Chain.H (L+1) U μ 0, openY (L+1) (fun _ => 1) U⁆ =
      (2 / (U:ℂ)) • (spinZ annihilator 0 - spinZ annihilator (Fin.last L)) :=
  dy_uncut (car_chain _) hU μ

/-- The first equality of (finiteedge), in extensive units. -/
theorem finiteedge (L : ℕ) (β : ℝ) {U : ℝ} (hU : U ≠ 0) (μ : ℝ) :
    Thermal.gibbs β (Chain.H (L+1) U μ 0)
      (Chain.J (L+1) .spin * openY (L+1) (fun _ => 1) U) =
      -(2 / (U:ℂ)) * Thermal.gibbs β (Chain.H (L+1) U μ 0)
        (Chain.P (L+1) .spin * (spinZ annihilator 0 - spinZ annihilator (Fin.last L))) := by
  have h := Line.gibbs_commutator β (Chain.H (L+1) U μ 0)
    (Chain.P (L+1) .spin * openY (L+1) (fun _ => 1) U)
  rw [lie_product, smul_add, ← smul_mul_assoc, ← mul_smul_comm, Chain.polar_derivative,
    openY_derivative _ hU] at h
  simp only [Thermal.gibbs, mul_smul_comm, mul_add, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, add_div, mul_div_assoc] at h
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left h

end Hubbard.Yangian
