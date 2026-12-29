module

public import Hubbard.LineRotationCovariant
public import Hubbard.CubicDomain

/-!
# The symmetric current-density contraction vanishes

In the occupation basis the physical Hamiltonian and densities are
symmetric under ordinary matrix transpose, whereas the currents are
skew. The Gibbs identity holds even on overlapping supports and passes
to the thermodynamic limit along the whole sequence.
-/

@[expose] public section
noncomputable section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator
namespace Hubbard.Line
open Fock

namespace TimeReversal
variable {L : ℕ} (x y : Fin L) (s : Spin)

theorem lower_transpose : (annihilator x s)ᵀ = star (annihilator x s) := by
  apply Matrix.ext
  intro a b
  have hr : star (Fock.phase siteOrder (x,s) a) = Fock.phase siteOrder (x,s) a := by
    rw [Fock.phase, star_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold Fock.sign
    split <;> simp
  rw [Matrix.transpose_apply, Matrix.star_apply, annihilator, lower_apply]
  split_ifs <;> simp only [hr, star_zero]

theorem hop_transpose : (hop annihilator x y s)ᵀ = hop annihilator y x s := by
  rw [hop, hop, Matrix.transpose_mul, ← lower_transpose, Matrix.transpose_transpose,
    lower_transpose]

theorem density_transpose (q : Channel) :
    (density annihilator q x)ᵀ = density annihilator q x := by
  cases q <;> simp only [density, charge, spinZ, num, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one, hop_transpose]

theorem flux_transpose : (flux annihilator x y s)ᵀ = -flux annihilator x y s := by
  rw [flux, Matrix.transpose_smul, Matrix.transpose_sub, hop_transpose, hop_transpose,
    ← smul_neg, neg_sub]

theorem current_transpose (q : Channel) :
    (current annihilator q x y)ᵀ = -current annihilator q x y := by
  cases q <;> simp only [current, spinCurrent, chargeCurrent, Matrix.transpose_add,
    Matrix.transpose_sub, flux_transpose] <;> abel

theorem bond_transpose : (bond annihilator x y)ᵀ = bond annihilator x y := by
  simp only [bond, Matrix.transpose_add, hop_transpose]
  rw [add_comm]

theorem H_transpose (L : ℕ) (u μ f : ℝ) :
    (Chain.H L u μ f)ᵀ = Chain.H L u μ f := by
  simp only [Chain.H, hamiltonian, Matrix.transpose_neg, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_sum, bond_transpose,
    Rotation.onsite _ (car_chain L), Matrix.transpose_mul, charge, spinZ, num,
    Matrix.transpose_one, hop_transpose]

theorem gibbs_transpose (β u μ f : ℝ) (A : Chain.Space L) :
    Thermal.gibbs β (Chain.H L u μ f) Aᵀ = Thermal.gibbs β (Chain.H L u μ f) A := by
  have hb : (Thermal.boltzmann β (Chain.H L u μ f))ᵀ =
      Thermal.boltzmann β (Chain.H L u μ f) := by
    rw [Thermal.boltzmann, ← Matrix.exp_transpose, Matrix.transpose_smul, H_transpose]
  rw [Thermal.gibbs, Thermal.gibbs, ← Matrix.trace_transpose (_ * A),
    Matrix.transpose_mul, hb, Matrix.trace_mul_comm]

theorem gibbs_skew (β u μ f : ℝ) {A : Chain.Space L} (hA : Aᵀ = -A) :
    Thermal.gibbs β (Chain.H L u μ f) A = 0 := by
  have h := gibbs_transpose β u μ f A
  rw [hA, Thermal.gibbs, mul_neg, Matrix.trace_neg, neg_div] at h
  exact neg_eq_self.mp h

end TimeReversal

open TimeReversal

theorem state_skew (p : Model) {X : Family} (hx : Quasi X)
    (hs : ∀ᶠ n in atTop, (X n)ᵀ = -X n) : state p (ofQuasi hx) = 0 := by
  refine tendsto_nhds_unique (hx.tendsto_state p) (tendsto_const_nhds.congr' ?_)
  filter_upwards [hs] with n hn
  rw [finite, expect, H_full]
  exact (gibbs_skew _ _ _ _ hn).symm

theorem state_current_density_add (p : Model) (q q' : Channel) (x y : ℤ) :
    state p (currentOp q x * densityOp q' y + densityOp q' y * currentOp q x) = 0 := by
  have hJ := (currentAt_local q x).quasi
  have hS := (densityAt_local q' y).quasi
  rw [currentOp, densityOp, ← ofQuasi_mul hJ hS, ← ofQuasi_mul hS hJ,
    ← ofQuasi_add (hJ.mul hS) (hS.mul hJ)]
  refine state_skew p _ (Eventually.of_forall fun n => ?_)
  simp only [Pi.add_apply, Pi.mul_apply, Matrix.transpose_add, Matrix.transpose_mul,
    currentAt, densityAt, dens, density_transpose, current_transpose, mul_neg, neg_mul]
  abel

theorem state_currentAxis_spinAxis_add (p : Model) (hh : p.h = 0)
    (a b : Axis) (x y : ℤ) :
    state p (currentAxis a x * spinAxis b y + spinAxis b y * currentAxis a x) = 0 := by
  rw [map_add, state_currentAxis_mul_spinAxis p hh, state_spinAxis_mul_currentAxis p hh]
  by_cases hab : a = b
  · rw [ite_eq_left hab, ite_eq_left hab.symm, ← map_add, state_current_density_add]
  · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab), add_zero]

theorem state_jordan_currentAxis_spinAxis (p : Model) (hh : p.h = 0)
    (a b : Axis) (x y : ℤ) :
    state p (Cubic.jordan (currentAxis a x) (spinAxis b y)) = 0 := by
  rw [Cubic.jordan, map_smul, state_currentAxis_spinAxis_add p hh, smul_zero]

end Hubbard.Line
